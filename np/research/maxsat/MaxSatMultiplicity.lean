import MaxSatBridge
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.MaxSatMultiplicity
open MaxSatBridge

def minimumCopies (f : CNF) : Nat :=
  (f.clauses.map (fun row => f.clauses.count row)).foldr min f.clauses.length

private theorem folded_bound (values : List Nat) (base : Nat) :
    values.foldr min base ≤ base ∧ ∀ x∈values, values.foldr min base≤x := by
  induction values with
  | nil => simp
  | cons a xs ih =>
    change min a (xs.foldr min base)≤base ∧ ∀ x∈a::xs, min a (xs.foldr min base)≤x
    refine ⟨Nat.le_trans (Nat.min_le_right _ _) ih.1,?_⟩
    intro x h
    rcases List.mem_cons.mp h with rfl | rest
    · exact Nat.min_le_left _ _
    · exact Nat.le_trans (Nat.min_le_right _ _) (ih.2 _ rest)

private theorem folded_positive (values : List Nat) (base : Nat) (positive : 0<base)
    (memberPositive : ∀ a∈values, 0<a) : 0<values.foldr min base := by
  induction values with
  | nil => exact positive
  | cons a rest ih =>
    have head := memberPositive a (List.mem_cons_self ..)
    have tail := ih (fun x mem => memberPositive x (List.mem_cons_of_mem _ mem))
    change 0<min a (rest.foldr min base)
    omega

theorem min_le_count (f : CNF) (row : List (Literal f.n)) (found : row∈f.clauses) :
    minimumCopies f≤f.clauses.count row :=
  (folded_bound _ _).2 _ (List.mem_map_of_mem found)

theorem min_le_length (f : CNF) : minimumCopies f≤f.clauses.length :=
  (folded_bound _ _).1

theorem positive (f : CNF) (some : 0<f.clauses.length) : 0<minimumCopies f := by
  apply folded_positive _ _ some
  intro count seen
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp seen
  exact List.count_pos_iff.mpr mem

private theorem count_le_filtered {A : Type} [BEq A] [LawfulBEq A]
    (xs : List A) (a : A) (p : A → Bool) (good : p a=true) :
    xs.count a ≤ (xs.filter p).length := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    by_cases same : x=a
    · subst x
      simpa [List.count_cons,good] using Nat.add_le_add_right ih 1
    · cases px : p x <;> simp [List.count_cons,same,px] at * <;> omega

theorem excluded_misses (f : CNF) (w : Fin f.n → Bool) (bad : ¬f.Satisfied w) :
    minimumCopies f≤misses f w := by
  have some : ∃ row∈f.clauses, hit w row=false := by
    apply Classical.byContradiction
    intro none
    apply bad
    apply (all_hits f w).mpr
    intro row member
    cases h : hit w row
    · exact False.elim (none ⟨row,member,h⟩)
    · rfl
  obtain ⟨row,mem,badRow⟩ := some
  exact Nat.le_trans (min_le_count f row mem)
    (count_le_filtered f.clauses row (fun row => !hit w row) (by simp [badRow]))

def cutoff (f : CNF) : Int :=
  if f.clauses.isEmpty then 0 else (f.clauses.length : Int)-(minimumCopies f : Int)+1

def output (f : CNF) : Threshold := ⟨f,cutoff f⟩

theorem cutoff_bounds (f : CNF) : 0≤cutoff f ∧ cutoff f≤(f.clauses.length : Int) := by
  have lo := min_le_length f
  by_cases empty : f.clauses.isEmpty = true
  · simp [cutoff,empty]
  · have some : 0<f.clauses.length := by simpa [List.isEmpty_iff,List.length_pos_iff] using empty
    have hi := positive f some
    simp only [cutoff,ite_eq_right empty]
    omega

theorem correct (f : CNF) : agrees f (cutoff f) := by
  intro w
  constructor
  · intro yes
    rw [(all_iff_score f w).mp yes]
    exact (cutoff_bounds f).2
  · intro accepted
    apply Classical.byContradiction
    intro bad
    by_cases empty : f.clauses.isEmpty = true
    · have eq := List.isEmpty_iff.mp empty
      apply bad
      exact (all_hits f w).mpr (by simp [eq])
    · have rejectCount := excluded_misses f w bad
      have total := score_partition f w
      simp only [cutoff,ite_eq_right empty] at accepted
      omega

def reduction : ParsimoniousReduction satProblem maxsatProblem where
  map := output
  witnesses f := (WitnessEquiv.refl _).restrict _ _ (correct f)

theorem field_dominance (f : CNF) :
    thresholdBits (output f)≤thresholdBits (unweighted f) := by
  let wide := SignedWidths.width (f.clauses.length : Int)
  have fit := SignedWidths.fits_width (f.clauses.length : Int)
  have lower : -(Int.ofNat (2^(wide-1))) ≤ cutoff f := by
    have pos := (cutoff_bounds f).1
    have nonnegative : 0≤Int.ofNat (2^(wide-1)) := Int.natCast_nonneg _
    omega
  exact SignedWidths.minimum _ _ (SignedWidths.positive _) ⟨lower,
    Int.lt_of_le_of_lt (cutoff_bounds f).2 fit.2⟩

/-- A word violating exactly the minimum number of copies certifies the
    attained signed width among all exact cutoffs on this fixed raw tape. -/
theorem attained_minimum (f : CNF) (w : Fin f.n → Bool)
    (nonempty : 0<f.clauses.length) (hits : misses f w=minimumCopies f)
    (q : Int) (b : Nat) (legal : 0<b) (fit : SignedWidths.fits q b) (same : agrees f q) :
    thresholdBits (output f)≤b := by
  have pos := positive f nonempty
  have total := score_partition f w
  have no : ¬f.Satisfied w := fun sat => by
    have all := (all_iff_score f w).mp sat
    omega
  have excluded := Int.lt_of_not_ge (fun h => no ((same w).mpr h))
  have notEmpty : ¬f.clauses.isEmpty = true := by
    intro yes
    simp [List.isEmpty_iff.mp yes] at nonempty
  have least : cutoff f≤q := by
    simp only [cutoff,ite_eq_right notEmpty]
    omega
  have lower : -(Int.ofNat (2^(b-1))) ≤ cutoff f := by
    have p := (cutoff_bounds f).1
    have nonnegative : 0≤Int.ofNat (2^(b-1)) := Int.natCast_nonneg _
    omega
  exact SignedWidths.minimum _ _ legal ⟨lower,Int.lt_of_le_of_lt least fit.2⟩

end NPFormal.MaxSatMultiplicity
