import CliqueSmallOptima
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.CliqueVerifiedLayouts
open GraphComplements (edgeCount)
open SubsetDuality (Instance)
open SubsetCountBounds (models)
open CliqueCapacity (bound coordinates)
open CliqueSmallOptima (exactFifteenOrder strictFifteenOrder)

attribute [local irreducible] SubsetCountBounds.models

def fifteen (m : Fin 7) : Instance :=
  if m.val≤5 then
    let (a,r) := coordinates m.val
    CliqueColex.padded a r (14-bound m.val)
  else CliqueCoreFrontier.reference 0 false

theorem fifteen_fits : ∀ e : Fin 6, (CliqueColex.graph (coordinates e.val).1 (coordinates e.val).2).n+
    bound e.val+1≤15 := by decide +kernel

theorem fifteen_parameters (m : Fin 7) :
    (fifteen m).graph.n=exactFifteenOrder m.val ∧ edgeCount (fifteen m).graph=m.val ∧
      models .clique (fifteen m)=15 := by
  by_cases small : m.val≤5
  · have row := CliqueCapacity.coordinates_valid m.val
    have fit := fifteen_fits ⟨m.val,by omega⟩
    have params := CliqueColex.padded_fit _ _ 15 row.1 fit
    simpa only [fifteen,ite_eq_left small,exactFifteenOrder,row.2,
      show 15-bound m.val-1=14-bound m.val by omega] using params
  · have val : m.val=6 := by have := m.isLt; omega
    unfold fifteen exactFifteenOrder
    rw [ite_eq_right small,ite_eq_right small,val]
    exact ⟨by decide +kernel,by decide +kernel,RankedSubsetOrder.count_target _ _⟩

abbrev nine := CliqueColex.graph 4 3
abbrev tenBase := CliquePadding.pad nine 1

def tenAttach (v : Fin tenBase.n) : Bool := CliqueIndexed.atom (some 5) v
def elevenAttach (v : Fin nine.n) : Bool := decide (v.val<2)

abbrev tenCore := CliqueColex.append tenBase tenAttach
abbrev elevenCore := CliqueColex.append nine elevenAttach

def thirty (m : Fin 13) : Instance :=
  if m.val≤9 then
    let (a,r) := coordinates m.val
    CliqueColex.padded a r (29-bound m.val)
  else if m.val=10 then CliquePadding.target tenCore 3 0
  else if m.val=11 then CliquePadding.target elevenCore 2 0
  else CliqueCoreFrontier.reference 0 true

theorem thirty_fits : ∀ e : Fin 10, (CliqueColex.graph (coordinates e.val).1 (coordinates e.val).2).n+
    bound e.val+1≤30 := by decide +kernel

theorem ten_complete (a b : Fin tenBase.n) (ha : tenAttach a=true) (hb : tenAttach b=true) (ne : a≠b) :
    tenBase.adjacent a b=true := by
  have first : a=5 := of_decide_eq_true ha
  have second : b=5 := of_decide_eq_true hb
  exact (ne (first.trans second.symm)).elim

theorem eleven_complete (a b : Fin nine.n) (ha : elevenAttach a=true) (hb : elevenAttach b=true) (ne : a≠b) :
    nine.adjacent a b=true := by
  have x : a.val<2 := of_decide_eq_true ha
  have y : b.val<2 := of_decide_eq_true hb
  let u : Fin 4 := ⟨a.val,by omega⟩
  let v : Fin 4 := ⟨b.val,by omega⟩
  have au : u.castSucc=a := Fin.ext rfl
  have bv : v.castSucc=b := Fin.ext rfl
  have diff : u≠v := fun same => ne (au.symm.trans ((congrArg Fin.castSucc same).trans bv))
  rw [← au,← bv]
  change (CliqueColex.extension 4 3).adjacent u.castSucc v.castSucc=true
  simpa only [CliqueColex.append,Fin.lastCases_castSucc] using bne_iff_ne.mpr diff

theorem ten_params : (CliquePadding.target tenCore 3 0).graph.n=10 ∧
    edgeCount (CliquePadding.target tenCore 3 0).graph=10 ∧
    models .clique (CliquePadding.target tenCore 3 0)=30 := by
  have one : VertexSubsets.card tenAttach=1 := CliqueIndexed.atom_card (n:=6) (some 5)
  have carry : CliqueDegreeCounts.total tenBase=CliqueDegreeCounts.total nine :=
    CliquePadding.large_count nine 1 2 (by decide)
  have cost : edgeCount nine=9 := CliqueColex.graph_edges 4 3 (by decide)
  have mass : CliqueDegreeCounts.total nine=18 := CliqueColex.graph_count 4 3 (by decide)
  have edge : edgeCount tenBase=9 := (CliquePadding.edges_same _ _).trans cost
  have size : edgeCount tenCore=10 := (CliqueColex.append_edges tenBase tenAttach).trans
    ((congrArg (· + VertexSubsets.card tenAttach) edge).trans (congrArg (9+·) one))
  have c19 : CliqueDegreeCounts.total tenCore=19 := by
    have computed := CliqueColex.append_count tenBase tenAttach ten_complete
    have base : CliqueDegreeCounts.total tenBase=18 := carry.trans mass
    have sum : CliqueDegreeCounts.total tenBase+(2^VertexSubsets.card tenAttach-1)=19 := by
      rw [base,one]
    exact computed.trans sum
  have build : models .clique (CliquePadding.target tenCore 3 0)=CliqueDegreeCounts.total tenCore+11 := by
    have decomposition := CliquePadding.count_formula tenCore 3 0
    rw [show max (0 : Int) 2=2 by decide,
      show CliqueLowThreshold.smallMass (tenCore.n+3) 0=11 by rfl] at decomposition
    exact decomposition
  exact ⟨rfl,(CliquePadding.edges_same _ _).trans size,build.trans (congrArg (· + 11) c19)⟩

theorem eleven_params : (CliquePadding.target elevenCore 2 0).graph.n=8 ∧
    edgeCount (CliquePadding.target elevenCore 2 0).graph=11 ∧
    models .clique (CliquePadding.target elevenCore 2 0)=30 := by
  have two : VertexSubsets.card elevenAttach=2 := by decide +kernel
  have cost : edgeCount nine=9 := CliqueColex.graph_edges 4 3 (by decide)
  have mass : CliqueDegreeCounts.total nine=18 := CliqueColex.graph_count 4 3 (by decide)
  have size : edgeCount elevenCore=11 := (CliqueColex.append_edges nine elevenAttach).trans
    ((congrArg (· + VertexSubsets.card elevenAttach) cost).trans (congrArg (9+·) two))
  have c21 : CliqueDegreeCounts.total elevenCore=21 := by
    have computed := CliqueColex.append_count nine elevenAttach eleven_complete
    have sum : CliqueDegreeCounts.total nine+(2^VertexSubsets.card elevenAttach-1)=21 := by
      rw [mass,two]
    exact computed.trans sum
  have build : models .clique (CliquePadding.target elevenCore 2 0)=CliqueDegreeCounts.total elevenCore+9 := by
    have decomposition := CliquePadding.count_formula elevenCore 2 0
    rw [show max (0 : Int) 2=2 by decide,
      show CliqueLowThreshold.smallMass (elevenCore.n+2) 0=9 by rfl] at decomposition
    exact decomposition
  exact ⟨rfl,(CliquePadding.edges_same _ _).trans size,build.trans (congrArg (· + 9) c21)⟩

theorem thirty_parameters (m : Fin 13) :
    (thirty m).graph.n=strictFifteenOrder m.val ∧ edgeCount (thirty m).graph=m.val ∧
      models .clique (thirty m)=30 := by
  by_cases small : m.val≤9
  · have row := CliqueCapacity.coordinates_valid m.val
    have fit := thirty_fits ⟨m.val,by omega⟩
    have params := CliqueColex.padded_fit _ _ 30 row.1 fit
    simpa only [thirty,ite_eq_left small,strictFifteenOrder,row.2,
      show 30-bound m.val-1=29-bound m.val by omega] using params
  · by_cases ten : m.val=10
    · unfold thirty strictFifteenOrder
      simp only [ite_eq_right small,ite_eq_left ten]
      rw [ten]
      exact ten_params
    · by_cases eleven : m.val=11
      · unfold thirty strictFifteenOrder
        simp only [ite_eq_right small,ite_eq_right ten,ite_eq_left eleven]
        rw [eleven]
        exact eleven_params
      · have val : m.val=12 := by have := m.isLt; omega
        unfold thirty strictFifteenOrder
        simp only [ite_eq_right small,ite_eq_right ten,ite_eq_right eleven]
        rw [val]
        exact ⟨by decide +kernel,by decide +kernel,RankedSubsetOrder.count_target _ _⟩

theorem fifteen_frontier_order :
    ∀ a b : Fin 7, a.val<b.val → exactFifteenOrder b.val<exactFifteenOrder a.val := by decide +kernel

theorem thirty_frontier_order :
    ∀ a b : Fin 13, a.val<b.val → strictFifteenOrder b.val<strictFifteenOrder a.val := by decide +kernel

def sixty : Instance := ⟨CliqueColex.graph 6 2,2⟩

theorem sixty_parameters : sixty.graph.n=7 ∧ edgeCount sixty.graph=17 ∧ models .clique sixty=60 := by
  refine ⟨rfl,(CliqueColex.graph_edges 6 2 (by decide)).trans (by decide +kernel),?_⟩
  exact (CliqueColex.graph_count 6 2 (by decide)).trans (by decide +kernel)

theorem sixty_exact_optimal_at_order (p : Instance) (same : models .clique p=60) :
    7≤p.graph.n ∧ (p.graph.n≤7 → 17≤edgeCount p.graph) := by
  have eligible : SubsetEdgeFrontier.eligible 2 false (models .clique p)=true := by
    rw [same]
    decide +kernel
  have smaller := CliqueCoreFrontier.reference_order p 2 false eligible
  have lower : (CliqueCoreFrontier.reference 2 false).graph.n=7 := by decide +kernel
  have n : 7≤p.graph.n := lower ▸ smaller
  exact ⟨n,fun cap => CliqueSmallOptima.sixty_at_seven p (by omega) 2 (by decide) same⟩

theorem sixty_strict_optimal_at_order (p : Instance) (d : Nat) (strict : 1<d) (same : models .clique p=30*d) :
    7≤p.graph.n ∧ (p.graph.n≤7 → 17≤edgeCount p.graph) := by
  have eligible : SubsetEdgeFrontier.eligible 1 true (models .clique p)=true :=
    (SubsetEdgeFrontier.eligible_iff _ _ _).mpr ⟨d,decide_eq_true strict,same⟩
  have smaller := CliqueCoreFrontier.reference_order p 1 true eligible
  have lower : (CliqueCoreFrontier.reference 1 true).graph.n=7 := by decide +kernel
  have n : 7≤p.graph.n := lower ▸ smaller
  exact ⟨n,fun cap => CliqueSmallOptima.sixty_at_seven p (by omega) d strict same⟩

end NPFormal.CliqueVerifiedLayouts
