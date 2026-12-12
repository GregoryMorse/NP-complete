import CliqueVerifiedLayouts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 0

namespace NPFormal.CliqueSixtyFrontier
open GraphComplements (edgeCount)
open SubsetDuality (Instance)
open SubsetCountBounds (models)
open CliqueCapacity (bound coordinates)
open CliqueDegreeCounts (total)
open CliqueSmallOptima (model_ub high_count_ub low_count_lb)

attribute [local irreducible] SubsetCountBounds.models

def order (m : Nat) : Nat :=
  if m≤14 then 59-bound m else if m=15 then 17 else if m=16 then 15 else 7

theorem exceptional_order (p : Instance) (d m : Nat) (strict : 1<d)
    (count : models .clique p=30*d) (edges : edgeCount p.graph=m) (exceptional : m=15 ∨ m=16) :
    (if m=15 then 17 else 15)≤p.graph.n := by
  classical
  have upper := model_ub p
  by_cases has : CliqueSetBounds.HasClique p.graph 6
  · have ⟨minimum,_⟩ := CliqueVerifiedLayouts.sixty_strict_optimal_at_order p d strict count
    have lower := CliqueSetBounds.contains_lower _ 6 (by decide) has
    have capacity := CliqueCapacity.total_le_bound p.graph
    have cap15 : bound 15=57 := by decide +kernel
    have cap16 : bound 16=58 := by decide +kernel
    rw [edges] at capacity
    have cap : total p.graph≤58 := by
      rcases exceptional with rfl | rfl <;> omega
    by_cases high : 2≤p.bound
    · have maxCount := high_count_ub p high
      omega
    · have minCount := low_count_lb p (by omega)
      by_cases fail : p.graph.n<(if m=15 then 17 else 15)
      · rcases exceptional with rfl | rfl <;> simp at fail <;> omega
      · omega
  · rcases exceptional with rfl | rfl
    · have cap := CliqueSmallOptima.without_six_fifteen p.graph edges has
      simp
      omega
    · have cap := CliqueSmallOptima.without_six_sixteen p.graph edges has
      simp
      omega

theorem strict_order (p : Instance) (d : Nat) (strict : 1<d) (count : models .clique p=30*d) :
    order (edgeCount p.graph)≤p.graph.n := by
  unfold order
  split
  · have lower := CliqueCapacity.threshold_order p 60 (by omega)
    omega
  · split
    · next eq =>
      simpa using exceptional_order p d 15 strict count eq (Or.inl rfl)
    · split
      · next eq =>
        simpa using exceptional_order p d 16 strict count eq (Or.inr rfl)
      · exact (CliqueVerifiedLayouts.sixty_strict_optimal_at_order p d strict count).1

theorem exact_order (p : Instance) (count : models .clique p=60) :
    order (edgeCount p.graph)≤p.graph.n :=
  strict_order p 2 (by decide) count

abbrev fourteen := CliqueColex.graph 5 4
abbrev isolated := CliquePadding.pad fourteen 1
def attachEdge (v : Fin isolated.n) : Bool := CliqueIndexed.atom (some 6) v
def attachPair (v : Fin fourteen.n) : Bool := decide (v.val<2)
abbrev coreFifteen := CliqueColex.append isolated attachEdge
abbrev coreSixteen := CliqueColex.append fourteen attachPair

def target (m : Fin 18) : Instance :=
  if m.val≤14 then
    let (a,r) := coordinates m.val
    CliqueColex.padded a r (59-bound m.val)
  else if m.val=15 then CliquePadding.target coreFifteen 9 0
  else if m.val=16 then CliquePadding.target coreSixteen 8 0
  else CliqueVerifiedLayouts.sixty

theorem fits : ∀ e : Fin 15, (CliqueColex.graph (coordinates e.val).1 (coordinates e.val).2).n+
    bound e.val+1≤60 := by decide +kernel

theorem edge_complete (a b : Fin isolated.n)
    (ha : attachEdge a=true) (hb : attachEdge b=true) (ne : a≠b) :
    isolated.adjacent a b=true := by
  have first : a=6 := of_decide_eq_true ha
  have second : b=6 := of_decide_eq_true hb
  exact (ne (first.trans second.symm)).elim

theorem pair_complete (a b : Fin fourteen.n)
    (ha : attachPair a=true) (hb : attachPair b=true) (ne : a≠b) :
    fourteen.adjacent a b=true := by
  have x : a.val<2 := of_decide_eq_true ha
  have y : b.val<2 := of_decide_eq_true hb
  let u : Fin 5 := ⟨a.val,by omega⟩
  let v : Fin 5 := ⟨b.val,by omega⟩
  have au : u.castSucc=a := Fin.ext rfl
  have bv : v.castSucc=b := Fin.ext rfl
  have diff : u≠v := fun same => ne (au.symm.trans ((congrArg Fin.castSucc same).trans bv))
  rw [← au,← bv]
  change (CliqueColex.extension 5 4).adjacent u.castSucc v.castSucc=true
  simpa only [CliqueColex.append,Fin.lastCases_castSucc] using bne_iff_ne.mpr diff

theorem fourteen_size : edgeCount fourteen=14 := CliqueColex.graph_edges 5 4 (by decide)

theorem fourteen_mass : total fourteen=41 := CliqueColex.graph_count 5 4 (by decide)

theorem padded_zero (g : SymmetricGraphs.Instance) (pad m n c : Nat)
    (size : g.n+pad=n) (edges : edgeCount g=m) (mass : total g+n+1=c) :
    (CliquePadding.target g pad 0).graph.n=n ∧
      edgeCount (CliquePadding.target g pad 0).graph=m ∧
      models .clique (CliquePadding.target g pad 0)=c := by
  refine ⟨size,(CliquePadding.edges_same _ _).trans edges,?_⟩
  have eq := CliquePadding.count_formula g pad 0
  rw [show max (0 : Int) 2=2 by decide] at eq
  change models .clique (CliquePadding.target g pad 0)=
    total g+CliqueLowThreshold.smallMass (g.n+pad) 0 at eq
  rw [size,show CliqueLowThreshold.smallMass n 0=n+1 by rfl] at eq
  exact eq.trans ((Nat.add_assoc _ _ _).symm.trans mass)

theorem fifteen_params : (CliquePadding.target coreFifteen 9 0).graph.n=17 ∧
    edgeCount (CliquePadding.target coreFifteen 9 0).graph=15 ∧
    models .clique (CliquePadding.target coreFifteen 9 0)=60 := by
  have one : VertexSubsets.card attachEdge=1 := CliqueIndexed.atom_card (n:=7) (some 6)
  have size : edgeCount isolated=14 := (CliquePadding.edges_same fourteen 1).trans fourteen_size
  have edges : edgeCount coreFifteen=15 :=
    (CliqueColex.append_edges isolated attachEdge).trans (by rw [size,one])
  have base : total isolated=41 :=
    (CliquePadding.large_count fourteen 1 2 (by decide)).trans fourteen_mass
  have plus : total isolated+(2^VertexSubsets.card attachEdge-1)=42 := by rw [base,one]
  have count : total coreFifteen=42 := (CliqueColex.append_count isolated attachEdge edge_complete).trans plus
  exact padded_zero coreFifteen 9 15 17 60 rfl edges ((congrArg (· + 17 + 1) count).trans rfl)

theorem sixteen_params : (CliquePadding.target coreSixteen 8 0).graph.n=15 ∧
    edgeCount (CliquePadding.target coreSixteen 8 0).graph=16 ∧
    models .clique (CliquePadding.target coreSixteen 8 0)=60 := by
  have two : VertexSubsets.card attachPair=2 := by decide +kernel
  have edges : edgeCount coreSixteen=16 :=
    (CliqueColex.append_edges fourteen attachPair).trans (by rw [fourteen_size,two])
  have plus : total fourteen+(2^VertexSubsets.card attachPair-1)=44 := by rw [fourteen_mass,two]
  have count : total coreSixteen=44 := (CliqueColex.append_count fourteen attachPair pair_complete).trans plus
  exact padded_zero coreSixteen 8 16 15 60 rfl edges ((congrArg (· + 15 + 1) count).trans rfl)

theorem parameters (m : Fin 18) :
    (target m).graph.n=order m.val ∧ edgeCount (target m).graph=m.val ∧ models .clique (target m)=60 := by
  by_cases small : m.val≤14
  · have row := CliqueCapacity.coordinates_valid m.val
    have fit := fits ⟨m.val,by omega⟩
    have params := CliqueColex.padded_fit _ _ 60 row.1 fit
    simpa only [target,ite_eq_left small,order,row.2,
      show 60-bound m.val-1=59-bound m.val by omega] using params
  · by_cases fifteen : m.val=15
    · unfold target order
      simp only [ite_eq_right small,ite_eq_left fifteen]
      rw [fifteen]
      exact fifteen_params
    · by_cases sixteen : m.val=16
      · unfold target order
        simp only [ite_eq_right small,ite_eq_right fifteen,ite_eq_left sixteen]
        rw [sixteen]
        exact sixteen_params
      · have val : m.val=17 := by have := m.isLt; omega
        unfold target order
        simp only [ite_eq_right small,ite_eq_right fifteen,ite_eq_right sixteen]
        rw [val]
        exact CliqueVerifiedLayouts.sixty_parameters

theorem decreasing : ∀ a b : Fin 18, a.val<b.val → order b.val<order a.val := by decide +kernel

theorem dominates (p : Instance) (d : Nat) (strict : 1<d) (count : models .clique p=30*d) :
    ∃ m : Fin 18, edgeCount (target m).graph≤edgeCount p.graph ∧ (target m).graph.n≤p.graph.n := by
  let edges := edgeCount p.graph
  let m : Fin 18 := ⟨min edges 17,by omega⟩
  have lower := strict_order p d strict count
  have equal : order m.val=order edges := by
    by_cases large : 17≤edges
    · simp [m,Nat.min_eq_right large,order,show ¬edges≤14 by omega,
        show edges≠15 by omega,show edges≠16 by omega]
    · rw [show m.val=edges from Nat.min_eq_left (by omega)]
  refine ⟨m,?_,?_⟩
  · rw [(parameters m).2.1]
    exact Nat.min_le_left _ _
  · rw [(parameters m).1,equal]
    exact lower

theorem optimal (m : Fin 18) (p : Instance) (d : Nat) (strict : 1<d) (count : models .clique p=30*d)
    (edges : edgeCount p.graph≤edgeCount (target m).graph)
    (vertices : p.graph.n≤(target m).graph.n) :
    edgeCount p.graph=edgeCount (target m).graph ∧ p.graph.n=(target m).graph.n := by
  have params := parameters m
  rw [params.1] at vertices ⊢
  rw [params.2.1] at edges ⊢
  have strictEdges : ¬edgeCount p.graph<m.val := by
    intro lt
    let e : Fin 18 := ⟨edgeCount p.graph,Nat.lt_trans lt m.isLt⟩
    have smaller := decreasing e m lt
    have lower := strict_order p d strict count
    change order m.val<order (edgeCount p.graph) at smaller
    omega
  have equal : edgeCount p.graph=m.val := by omega
  have lower := strict_order p d strict count
  rw [equal] at lower
  omega

end NPFormal.CliqueSixtyFrontier
