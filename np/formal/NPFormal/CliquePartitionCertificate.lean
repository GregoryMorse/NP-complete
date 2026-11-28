import NPFormal.SubsetPolaritySelection
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.CliquePartitionCertificate
open VertexSubsets

def classesCheck (g : SymmetricGraphs.Instance) (r : Nat) (label : Fin g.n → Fin r) : Bool :=
  (List.finRange g.n).all (fun u => (List.finRange g.n).all (fun v =>
    decide (u≠v → label u=label v → g.adjacent u v=true)))

def independentCheck (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) : Bool :=
  (List.finRange g.n).all (fun u => (List.finRange g.n).all (fun v =>
    decide (u≠v → g.adjacent u v=true → ¬(w u=true ∧ w v=true))))

theorem classes_check_iff (g : SymmetricGraphs.Instance) (r : Nat) (label : Fin g.n → Fin r) :
    classesCheck g r label=true ↔ (∀ u v, u≠v → label u=label v → g.adjacent u v=true) := by
  simp only [classesCheck,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]

theorem independent_check_iff (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) :
    independentCheck g w=true ↔ independent g w := by
  simp only [independentCheck,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq,independent]

def check (g : SymmetricGraphs.Instance) (r : Nat) (label : Fin g.n → Fin r) (w : Fin g.n → Bool) : Bool :=
  classesCheck g r label && independentCheck g w && decide (card w=r)

theorem check_iff (g : SymmetricGraphs.Instance) (r : Nat) (label : Fin g.n → Fin r) (w : Fin g.n → Bool) :
    check g r label w=true ↔ (∀ u v, u≠v → label u=label v → g.adjacent u v=true) ∧
      independent g w ∧ card w=r := by
  simp only [check,Bool.and_eq_true,classes_check_iff,independent_check_iff,decide_eq_true_eq]
  exact and_assoc

theorem independent_upper (g : SymmetricGraphs.Instance) (r : Nat)
    (label : Fin g.n → Fin r)
    (classes : ∀ u v, u≠v → label u=label v → g.adjacent u v=true)
    (w : Fin g.n → Bool) (valid : independent g w) : card w≤r := by
  let selected := (List.finRange g.n).filter w
  have unique : selected.Nodup := (List.nodup_finRange g.n).filter _
  have mapped : (selected.map label).Nodup := by
    apply List.pairwise_map.mpr
    apply unique.imp_of_mem
    intro u v first last different same
    have left : w u=true := (List.mem_filter.mp first).2
    have right : w v=true := (List.mem_filter.mp last).2
    exact valid u v different (classes u v different same) ⟨left,right⟩
  have bound := mapped.length_le_of_subset (l₂:=List.finRange r) (by
    intro i _
    exact List.mem_finRange i)
  change selected.length≤r
  simpa only [List.length_map,List.length_finRange] using bound

theorem independent_sizes (g : SymmetricGraphs.Instance) (r : Nat)
    (label : Fin g.n → Fin r)
    (classes : ∀ u v, u≠v → label u=label v → g.adjacent u v=true)
    (w : Fin g.n → Bool) (valid : independent g w) (size : card w=r) (k : Nat) :
    (∃ x : Fin g.n → Bool, independent g x ∧ card x=k) ↔ k≤r := by
  constructor
  · rintro ⟨x,sound,count⟩
    have upper := independent_upper g r label classes x sound
    omega
  · intro small
    refine ⟨FiniteSelections.shrink g.n w k,FiniteSelections.independent_shrink g w k valid,?_⟩
    exact FiniteSelections.shrink_card g.n w k (by omega)

theorem cover_sizes (g : SymmetricGraphs.Instance) (r : Nat)
    (label : Fin g.n → Fin r)
    (classes : ∀ u v, u≠v → label u=label v → g.adjacent u v=true)
    (w : Fin g.n → Bool) (valid : independent g w) (size : card w=r)
    (k : Nat) (upper : k≤g.n) :
    (∃ x : Fin g.n → Bool, cover g x ∧ card x=k) ↔ g.n-r≤k := by
  constructor
  · rintro ⟨x,sound,count⟩
    have opposite := (cover_negate_independent g x).mp sound
    have bound := independent_upper g r label classes (negate x) opposite
    have total := complement_card x
    omega
  · intro small
    have total := complement_card w
    have initial : cover g (negate w) :=
      (cover_negate_independent g (negate w)).mpr (by simpa only [negate_negate] using valid)
    refine ⟨FiniteSelections.extend (negate w) k,FiniteSelections.cover_extend g (negate w) k initial,?_⟩
    apply FiniteSelections.extend_card
    · omega
    · exact upper


open SubsetDuality SubsetRows

theorem certified_one (kind : Kind) (p : Instance) (r : Nat)
    (label : Fin p.graph.n → Fin r)
    (classes : ∀ u v, u≠v → label u=label v → (conflictGraph kind p.graph).adjacent u v=true)
    (w : Fin p.graph.n → Bool) (valid : independent (conflictGraph kind p.graph) w)
    (size : card w=r) (k : Nat) (bound : p.bound=(k : Int)) (upper : k≤p.graph.n) :
    (∃ mask : Fin p.graph.n → Bool, (SubsetFieldWidths.emitted kind p true mask).rhsBits=1) ↔
      (if isCover kind then k≤r else p.graph.n-r≤k) := by
  apply (SubsetSwitch.exists_one kind p k bound upper).trans
  by_cases mode : isCover kind=true
  · rw [ite_eq_left mode,ite_eq_left mode]
    exact independent_sizes (conflictGraph kind p.graph) r label classes w valid size k
  · rw [ite_eq_right mode,ite_eq_right mode]
    exact cover_sizes (conflictGraph kind p.graph) r label classes w valid size k upper

theorem certified_two_optimal (kind : Kind) (p : Instance) (r : Nat)
    (label : Fin p.graph.n → Fin r)
    (classes : ∀ u v, u≠v → label u=label v → (conflictGraph kind p.graph).adjacent u v=true)
    (w : Fin p.graph.n → Bool) (valid : independent (conflictGraph kind p.graph) w)
    (size : card w=r) (k : Nat) (bound : p.bound=(k : Int)) (upper : k≤p.graph.n)
    (large : ¬(if isCover kind then k≤r else p.graph.n-r≤k))
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p)
    (other : Fin p.graph.n → Bool) :
    ILPCosts.Below
      (SubsetFieldWidths.emitted kind p true (FiniteSelections.ofSize p.graph.n k))
      (SubsetFieldWidths.emitted kind p true other) := by
  apply SubsetSwitch.no_one_optimal kind p k bound upper e member _ other
  intro found
  have widths := (SubsetSwitch.exists_one kind p k bound upper).mpr found
  exact large ((certified_one kind p r label classes w valid size k bound upper).mp widths)


def candidateMask (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) (k : Nat) :
    Fin p.graph.n → Bool :=
  if isCover kind then FiniteSelections.shrink p.graph.n w k
  else negate (FiniteSelections.shrink p.graph.n w (p.graph.n-k))

theorem candidate_facts (kind : Kind) (p : Instance) (r : Nat)
    (w : Fin p.graph.n → Bool) (valid : independent (conflictGraph kind p.graph) w)
    (size : card w=r) (k : Nat) (upper : k≤p.graph.n)
    (feasible : if isCover kind then k≤r else p.graph.n-r≤k) :
    (if isCover kind then independent (conflictGraph kind p.graph) (candidateMask kind p w k)
      else cover (conflictGraph kind p.graph) (candidateMask kind p w k)) ∧
      card (candidateMask kind p w k)=k := by
  by_cases mode : isCover kind=true
  · rw [ite_eq_left mode] at feasible ⊢
    rw [candidateMask,ite_eq_left mode]
    exact ⟨FiniteSelections.independent_shrink (conflictGraph kind p.graph) w k valid,
      FiniteSelections.shrink_card p.graph.n w k (by omega)⟩
  · rw [ite_eq_right mode] at feasible ⊢
    rw [candidateMask,ite_eq_right mode]
    have enough : p.graph.n-k≤card w := by omega
    have taken := FiniteSelections.shrink_card p.graph.n w (p.graph.n-k) enough
    have validTaken := FiniteSelections.independent_shrink (conflictGraph kind p.graph) w (p.graph.n-k) valid
    have clear := complement_card (FiniteSelections.shrink p.graph.n w (p.graph.n-k))
    constructor
    · apply (cover_negate_independent (conflictGraph kind p.graph) _).mpr
      exact Eq.mpr (congrArg (independent (conflictGraph kind p.graph))
        (negate_negate (FiniteSelections.shrink p.graph.n w (p.graph.n-k)))) validTaken
    · omega

theorem candidate_one (kind : Kind) (p : Instance) (r : Nat)
    (w : Fin p.graph.n → Bool) (valid : independent (conflictGraph kind p.graph) w)
    (size : card w=r) (k : Nat) (bound : p.bound=(k : Int)) (upper : k≤p.graph.n)
    (feasible : if isCover kind then k≤r else p.graph.n-r≤k) :
    (SubsetFieldWidths.emitted kind p true (candidateMask kind p w k)).rhsBits=1 := by
  have facts := candidate_facts kind p r w valid size k upper feasible
  apply (SubsetSwitch.width_character kind p (candidateMask kind p w k)).mpr
  refine ⟨facts.1,?_⟩
  rw [facts.2,bound]
  split <;> omega

def optimalMask (kind : Kind) (p : Instance) (r : Nat) (w : Fin p.graph.n → Bool) (k : Nat) :
    Fin p.graph.n → Bool :=
  if (if isCover kind then k≤r else p.graph.n-r≤k) then candidateMask kind p w k
  else FiniteSelections.ofSize p.graph.n k

theorem certified_optimal (kind : Kind) (p : Instance) (r : Nat)
    (label : Fin p.graph.n → Fin r)
    (classes : ∀ u v, u≠v → label u=label v → (conflictGraph kind p.graph).adjacent u v=true)
    (w : Fin p.graph.n → Bool) (valid : independent (conflictGraph kind p.graph) w)
    (size : card w=r) (k : Nat) (bound : p.bound=(k : Int)) (upper : k≤p.graph.n)
    (e : Fin p.graph.n × Fin p.graph.n) (member : e∈conflicts kind p)
    (other : Fin p.graph.n → Bool) :
    ILPCosts.Below
      (SubsetFieldWidths.emitted kind p true (optimalMask kind p r w k))
      (SubsetFieldWidths.emitted kind p true other) := by
  by_cases feasible : if isCover kind then k≤r else p.graph.n-r≤k
  · rw [optimalMask,ite_eq_left feasible]
    exact SubsetSwitch.one_optimal kind p _ other e member
      (candidate_one kind p r w valid size k bound upper feasible)
  · rw [optimalMask,ite_eq_right feasible]
    exact certified_two_optimal kind p r label classes w valid size k bound upper feasible e member other


end NPFormal.CliquePartitionCertificate
