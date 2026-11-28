import NPFormal.SubsetRows
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetKernels
open SubsetDuality SubsetRows VertexSubsets

def impossible (kind : Kind) (p : Instance) : Bool :=
  if isCover kind then decide (p.bound<0) else decide ((p.graph.n : Int)<p.bound)

def extreme (kind : Kind) (p : Instance) : Bool :=
  if isCover kind then decide (p.bound=0) else decide (p.bound=(p.graph.n : Int))

def canonical (kind : Kind) (p : Instance) : Fin p.graph.n → Bool := fun _ => !(isCover kind)

theorem impossible_empty (kind : Kind) (p : Instance) (bad : impossible kind p=true)
    (w : Fin p.graph.n → Bool) (accepted : valid kind p w) : False := by
  have cardinal := ((source_characterization kind p w).mp accepted).1
  have total := complement_card w
  unfold impossible at bad
  cases flag : isCover kind <;> simp [flag] at bad <;>
    simp [cardinalCondition,flag] at cardinal <;> omega

theorem extreme_word (kind : Kind) (p : Instance) (boundary : extreme kind p=true)
    (w : Fin p.graph.n → Bool) (accepted : valid kind p w) : w=canonical kind p := by
  have cardinal := ((source_characterization kind p w).mp accepted).1
  have total := complement_card w
  unfold extreme at boundary
  cases flag : isCover kind
  · simp [flag] at boundary
    simp [cardinalCondition,flag,boundary] at cardinal
    have zero : card (negate w)=0 := by omega
    funext i
    have value := FiniteRegions.zero_at (List.finRange p.graph.n) (negate w) zero i (List.mem_finRange i)
    change Bool.not (w i)=false at value
    cases bit : w i <;> simp [canonical,flag,bit] at value ⊢
  · simp [flag] at boundary
    simp [cardinalCondition,flag,boundary] at cardinal
    funext i
    have value := FiniteRegions.zero_at (List.finRange p.graph.n) w cardinal i (List.mem_finRange i)
    simpa [canonical,flag] using value

theorem canonical_count (kind : Kind) (p : Instance) :
    card (canonical kind p)=(if isCover kind then 0 else p.graph.n) := by
  unfold canonical card FiniteRegions.card
  cases flag : isCover kind <;> simp [flag]
  have same : (List.finRange p.graph.n).filter (fun _ => true)=List.finRange p.graph.n :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  exact (congrArg List.length same).trans List.length_finRange

theorem canonical_cardinal (kind : Kind) (p : Instance) (boundary : extreme kind p=true) :
    cardinalCondition kind p (canonical kind p) := by
  have count := canonical_count kind p
  unfold extreme at boundary
  cases flag : isCover kind <;> simp [flag] at boundary count <;>
    simp [cardinalCondition,flag,boundary,count]

theorem canonical_edges (kind : Kind) (p : Instance) :
    edgeCondition kind p (canonical kind p) ↔ (conflicts kind p).length=0 := by
  have empty : (∀ a b, ¬(a,b)∈conflicts kind p) ↔ conflicts kind p=[] := by
    constructor
    · intro absent
      cases table : conflicts kind p with
      | nil => rfl
      | cons e es =>
        have member : (e.1,e.2)∈conflicts kind p := by simp [table]
        exact False.elim (absent e.1 e.2 member)
    · intro none a b
      simp [none]
  cases flag : isCover kind <;>
    simpa [edgeCondition,pairCondition,canonical,flag,List.length_eq_zero_iff] using empty

theorem canonical_source (kind : Kind) (p : Instance) (boundary : extreme kind p=true) :
    valid kind p (canonical kind p) ↔ (conflicts kind p).length=0 := by
  rw [source_characterization]
  have cardinal := canonical_cardinal kind p boundary
  simpa only [cardinal,true_and] using canonical_edges kind p

theorem extreme_empty (kind : Kind) (p : Instance) (boundary : extreme kind p=true)
    (nonzero : (conflicts kind p).length≠0) (w : Fin p.graph.n → Bool) (accepted : valid kind p w) : False := by
  have same := extreme_word kind p boundary w accepted
  have chosen := Eq.mp (congrArg (valid kind p) same) accepted
  exact nonzero ((canonical_source kind p boundary).mp chosen)

end NPFormal.SubsetKernels
