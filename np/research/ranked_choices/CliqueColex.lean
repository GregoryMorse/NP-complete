import CliqueCapacity
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueColex
open CliqueCapacity (budget capacity pairs)
open CliqueDegreeCounts (total adjacent degree)
open SubsetCountBounds (models truth truth_iff)
open VertexSubsets (card)
open GraphComplements (edgeCount)
open BitThresholdRank (tail)

abbrev full (n : Nat) : SymmetricGraphs.Instance where
  n := n
  adjacent a b := a != b
  symmetric a b := by
    by_cases same : a=b
    · subst b
      rfl
    · change (a != b)=(b != a)
      rw [bne_iff_ne.mpr same,bne_iff_ne.mpr (Ne.symm same)]

theorem full_edges (n : Nat) : edgeCount (full n)=pairs n := by
  change ((PermutationMatrix.pairs n).filter (fun (a,b) => a != b)).length=_
  rw [List.filter_eq_self.mpr]
  intro ⟨a,b⟩ h
  have lt := (PermutationMatrix.mem_pairs _ _ _).mp h
  exact bne_iff_ne.mpr (fun eq => Nat.lt_irrefl _ (by simpa only [eq] using lt))

theorem tail_all (n : Nat) : tail n 0=2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tail n 0+tail n 0=2^(n+1)
    rw [ih,Nat.pow_succ]
    omega

theorem complete_count (g : SymmetricGraphs.Instance)
    (complete : ∀ a b, a≠b → g.adjacent a b=true) :
    total g=2^g.n-g.n-1 := by
  have test (w : Fin g.n → Bool) : truth .clique ⟨g,2⟩ w=decide (2≤card w) := by
    apply Bool.eq_iff_iff.mpr
    rw [truth_iff .clique ⟨g,2⟩ w,decide_eq_true_eq]
    constructor
    · intro ok
      exact Int.ofNat_le.mp ok.1
    · intro ok
      exact ⟨Int.ofNat_le.mpr ok,fun a b ne _ _ => complete a b ne⟩
  have count : total g=tail g.n 2 := by
    unfold CliqueDegreeCounts.total models
    rw [funext test,BitThresholdRank.tail_count]
  have zero := tail_all g.n
  have one := CliqueLowThreshold.low_gap_one g.n
  have two := CliqueLowThreshold.low_gap_two g.n
  omega

theorem full_count (n : Nat) : total (full n)=2^n-n-1 :=
  complete_count (full n) (fun _ _ ne => bne_iff_ne.mpr ne)

abbrev append (g : SymmetricGraphs.Instance) (attach : Fin g.n → Bool) : SymmetricGraphs.Instance where
  n := g.n+1
  adjacent := Fin.lastCases (Fin.lastCases false attach)
    (fun a => Fin.lastCases (attach a) (g.adjacent a))
  symmetric a b := by
    revert a b
    apply Fin.lastCases
    · apply Fin.lastCases <;> simp
    · intro a
      apply Fin.lastCases <;> simp [g.symmetric]

theorem same_graph {n : Nat} {f h : Fin n → Fin n → Bool}
    {fg : ∀ a b,f a b=f b a} {hg : ∀ a b,h a b=h b a} (eq : f=h) :
    (⟨n,f,fg⟩ : SymmetricGraphs.Instance)=⟨n,h,hg⟩ := by cases eq; rfl

theorem detach_append (g : SymmetricGraphs.Instance) (attach : Fin g.n → Bool) :
    CliqueDegreeCounts.detach (append g attach) (Fin.last g.n)=CliquePadding.pad g 1 := by
  apply same_graph
  funext a b
  have iso : (Fin.last g.n : Fin (g.n+1))=(0 : Fin 1).natAdd g.n := by apply Fin.ext; rfl
  have ne (v : Fin g.n) : v.castSucc≠Fin.last g.n :=
    fun eq => (Nat.ne_of_lt v.isLt) (congrArg Fin.val eq)
  revert a b
  apply Fin.lastCases
  · intro b
    change (if Fin.last g.n=Fin.last g.n ∨ b=Fin.last g.n then false else _)=_
    simp [iso]
  · intro a
    apply Fin.lastCases
    · change (if a.castSucc=Fin.last g.n ∨ Fin.last g.n=Fin.last g.n then false else _)=_
      have cast : a.castSucc=a.castAdd 1 := rfl
      simp [iso,cast]
    · intro b
      change (if a.castSucc=Fin.last g.n ∨ b.castSucc=Fin.last g.n then false else _)=_
      simp only [ne,false_or,ite_false,Fin.lastCases_castSucc]
      have cast (v : Fin g.n) : v.castSucc=v.castAdd 1 := rfl
      simp only [CliquePadding.pad,cast,Fin.addCases_left]

theorem prefix_count (n r : Nat) :
    ((List.finRange n).filter (fun j => decide (j.val<r))).length=min n r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.finRange_succ_last,List.filter_append,List.length_append,List.filter_map]
    simp only [List.length_map,Function.comp_def,Fin.val_castSucc,ih,Fin.val_last]
    by_cases inside : n<r <;> simp [inside] <;> omega

theorem last_test (g : SymmetricGraphs.Instance) (attach : Fin g.n → Bool) (a : Fin g.n) :
    adjacent (append g attach) (Fin.last g.n) a.castSucc=attach a := by
  have ne : Fin.last g.n≠a.castSucc := fun eq => (Nat.ne_of_lt a.isLt).symm (congrArg Fin.val eq)
  simp [adjacent,ne]

theorem last_self (g : SymmetricGraphs.Instance) (attach : Fin g.n → Bool) :
    adjacent (append g attach) (Fin.last g.n) (Fin.last g.n)=false := by simp [adjacent]

theorem append_degree (g : SymmetricGraphs.Instance) (attach : Fin g.n → Bool) :
    degree (append g attach) (Fin.last g.n)=card attach := by
  unfold CliqueDegreeCounts.degree CliqueDegreeCounts.neighbors
  rw [List.finRange_succ_last,List.filter_append,List.length_append,List.filter_map]
  simp only [List.length_map,Function.comp_def,last_test,last_self,List.filter_cons,List.filter_nil,
    Bool.false_eq_true,ite_false,List.length_nil,Nat.add_zero,card,FiniteRegions.card]

theorem append_edges (g : SymmetricGraphs.Instance) (attach : Fin g.n → Bool) :
    edgeCount (append g attach)=edgeCount g+card attach := by
  have eq := CliqueDegreeCounts.edges_detach (append g attach) (Fin.last g.n)
  rw [detach_append,CliquePadding.edges_same,append_degree] at eq
  exact eq

theorem append_neighbors (g : SymmetricGraphs.Instance) (attach : Fin g.n → Bool)
    (complete : ∀ a b, attach a=true → attach b=true → a≠b → g.adjacent a b=true) :
    ∀ a b, adjacent (append g attach) (Fin.last g.n) a=true →
      adjacent (append g attach) (Fin.last g.n) b=true → a≠b → (append g attach).adjacent a b=true := by
  intro a b
  revert a b
  apply Fin.lastCases
  · intro b h
    rw [last_self] at h
    cases h
  · intro a
    apply Fin.lastCases
    · intro _ h
      rw [last_self] at h
      cases h
    · intro b ha hb ne
      rw [last_test] at ha hb
      have good := complete a b ha hb (fun same => ne (congrArg Fin.castSucc same))
      simpa only [append,Fin.lastCases_castSucc] using good

theorem append_count (g : SymmetricGraphs.Instance) (attach : Fin g.n → Bool)
    (complete : ∀ a b, attach a=true → attach b=true → a≠b → g.adjacent a b=true) :
    total (append g attach)=total g+(2^card attach-1) := by
  have pieces := CliqueDegreeCounts.count_detach (append g attach) (Fin.last g.n)
  rw [detach_append] at pieces
  have residual : total (CliquePadding.pad g 1)=total g := CliquePadding.large_count g 1 2 (by decide)
  have exactLost := CliqueDegreeCounts.complete_neighbors (append g attach) (Fin.last g.n)
    (append_neighbors g attach complete)
  rw [append_degree] at exactLost
  have lost : CountCubes.count (CliqueDegreeCounts.withVertex (append g attach) (Fin.last g.n))=
      2^card attach-1 := by omega
  exact pieces.trans (by rw [residual,lost])

abbrev extension (a r : Nat) := append (full a) (fun u => decide (u.val<r))

theorem degree_partial (a r : Nat) (fits : r≤a) : degree (extension a r) (Fin.last a)=r := by
  have h := append_degree (full a) (fun u => decide (u.val<r))
  rw [h]
  exact (prefix_count a r).trans (Nat.min_eq_right fits)

theorem partial_neighbors (a r : Nat) :
    ∀ x y, adjacent (extension a r) (Fin.last a) x=true → adjacent (extension a r) (Fin.last a) y=true →
      x≠y → (extension a r).adjacent x y=true := by
  intro x y
  revert x y
  apply Fin.lastCases
  · intro y impossible
    rw [last_self] at impossible
    cases impossible
  · intro u
    apply Fin.lastCases
    · intro _ impossible
      rw [last_self] at impossible
      cases impossible
    · intro v _ _ diff
      have ne : u≠v := fun eq => diff (congrArg Fin.castSucc eq)
      simp [ne]

def graph (a r : Nat) : SymmetricGraphs.Instance := if r=0 then full a else extension a r

theorem graph_order (a r : Nat) : (graph a r).n=if r=0 then a else a+1 := by
  unfold graph
  split <;> rfl

theorem graph_edges (a r : Nat) (fit : r≤a) : edgeCount (graph a r)=budget a r := by
  unfold graph
  split
  · next zero => simp [full_edges,budget,zero]
  · have eq := CliqueDegreeCounts.edges_detach (extension a r) (Fin.last a)
    rw [detach_append,CliquePadding.edges_same,full_edges,degree_partial a r fit] at eq
    exact eq

theorem graph_count (a r : Nat) (fit : r≤a) : total (graph a r)=capacity a r := by
  unfold graph
  split
  · next zero =>
    have count := full_count a
    have enough := CliqueCapacity.room a 0
    simp only [zero,Nat.pow_zero,capacity] at *
    omega
  · have eq := CliqueDegreeCounts.count_detach (extension a r) (Fin.last a)
    rw [detach_append] at eq
    have restrict := CliquePadding.large_count (full a) 1 2 (by decide)
    have c := CliqueDegreeCounts.complete_neighbors (extension a r) (Fin.last a) (partial_neighbors a r)
    rw [degree_partial a r fit] at c
    have cap := full_count a
    have enough := CliqueCapacity.room a 0
    simp only [Nat.pow_zero] at enough
    change total (CliquePadding.pad (full a) 1)=total (full a) at restrict
    change total (extension a r)=total (CliquePadding.pad (full a) 1)+_ at eq
    unfold capacity
    omega

def padded (a r size : Nat) : SubsetDuality.Instance :=
  CliquePadding.target (graph a r) (size-(graph a r).n) 0

theorem padded_fit (a r required : Nat) (radix : r<a)
    (fits : (graph a r).n+capacity a r+1≤required) :
    let dest := padded a r (required-capacity a r-1)
    dest.graph.n=required-capacity a r-1 ∧ edgeCount dest.graph=budget a r ∧
      models .clique dest=required := by
  let g := graph a r
  let n := required-capacity a r-1
  have order : g.n+(n-g.n)=n := by dsimp [n,g]; omega
  refine ⟨order,?_,?_⟩
  · exact (CliquePadding.edges_same g _).trans (graph_edges a r (by omega))
  · have eq := CliquePadding.count_formula g (n-g.n) 0
    change models .clique (padded a r n)=total g+CliqueLowThreshold.smallMass (g.n+(n-g.n)) 0 at eq
    rw [order,graph_count a r (by omega : r≤a)] at eq
    simp only [CliqueLowThreshold.smallMass,show (0 : Int)≤0 by decide,show (0 : Int)≤1 by decide,ite_true] at eq
    dsimp [n] at eq
    omega

end NPFormal.CliqueColex
