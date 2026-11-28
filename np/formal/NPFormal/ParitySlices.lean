import NPFormal.CNFSlices
import NPFormal.ParityRelations
import NPFormal.FiniteRegions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ParitySlices
open GadgetSubstitution ParityRelations CNFSlices FiniteRegions

def Correct {H : Type} (rows : Formula (Sum (Fin 4) H)) : Prop :=
  (∀ w tag,evaluate .cnf rows (Sum.elim w tag)=true → Even w) ∧
  (∀ w,Even w → ∃ tag,evaluate .cnf rows (Sum.elim w tag)=true)

theorem redundant {H : Type} (rows : Formula (Sum (Fin 4) H))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) :
    ∀ w,∀ row∈rows,row.any isPrivate=false → (boundaryRow row).any (fun l => l.eval w)=true := by
  intro w row member none
  apply short_implicate (boundaryRow row) (by have total := row_lengths row;have large := width row member;omega)
  intro source even
  obtain ⟨tag,accepted⟩ := correct.2 source even
  rw [CNFSlices.evaluate_eq] at accepted
  have rowTrue := List.all_eq_true.mp accepted row member
  rw [row_truth,no_private_fixed tag row none,Bool.false_or] at rowTrue
  exact rowTrue

theorem slice_semantics {H : Type} (tag : H → Bool) (rows : Formula (Sum (Fin 4) H))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) (w : Fin 4 → Bool) :
    evaluate .cnf (slice tag rows) w=evaluate .cnf rows (Sum.elim w tag) :=
  slice_truth tag rows w (redundant rows width correct w)

theorem slice_capacity {H : Type} (tag : H → Bool) (rows : Formula (Sum (Fin 4) H))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) :
    CountCubes.count (fun w => evaluate .cnf rows (Sum.elim w tag))≤4 := by
  have result := binary_cnf_capacity (slice tag rows) (CNFSlices.width tag rows 2 width)
    (fun w accepted => correct.1 w tag ((slice_semantics tag rows width correct w) ▸ accepted))
  have same : (evaluate .cnf (slice tag rows))=(fun w => evaluate .cnf rows (Sum.elim w tag)) :=
    funext (slice_semantics tag rows width correct)
  rw [same] at result
  exact result

def completions {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h))) (w : Fin 4 → Bool) : Nat :=
  CountCubes.count (fun tag => evaluate .cnf rows (Sum.elim w tag))

def Uniform {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h))) (q : Nat) : Prop :=
  ∀ w,completions rows w=if Even w then q else 0

def total {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h))) : Nat :=
  mass (CanonicalColumns.columns 4).values (completions rows)

theorem count_positive {n : Nat} (predicate : (Fin n → Bool) → Bool) :
    0<CountCubes.count predicate ↔ ∃ w,predicate w=true := by
  constructor
  · intro positive
    have nonempty : (CanonicalColumns.columns n).values.filter predicate≠[] := by
      intro empty;simp [CountCubes.count,empty] at positive
    obtain ⟨w,member⟩ := List.exists_mem_of_ne_nil _ nonempty
    exact ⟨w,(List.mem_filter.mp member).2⟩
  · rintro ⟨w,accepted⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨(CanonicalColumns.columns n).complete w,accepted⟩)

theorem uniform_correct {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h))) (q : Nat)
    (positive : 0<q) (uniform : Uniform rows q) : Correct rows := by
  constructor
  · intro w tag accepted
    have nonempty := (count_positive (fun helper => evaluate .cnf rows (Sum.elim w helper))).mpr ⟨tag,accepted⟩
    change 0<completions rows w at nonempty
    rw [uniform w] at nonempty
    split at nonempty <;> omega
  · intro w even
    apply (count_positive (fun helper => evaluate .cnf rows (Sum.elim w helper))).mp
    change 0<completions rows w
    simpa only [uniform w,even,ite_true] using positive

theorem total_swap {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h))) :
    total rows=mass (CanonicalColumns.columns h).values
      (fun tag => CountCubes.count (fun w => evaluate .cnf rows (Sum.elim w tag))) := by
  have convert (xs : List (Fin h → Bool)) (w : Fin 4 → Bool) :
      card xs (fun tag => evaluate .cnf rows (Sum.elim w tag))=
      mass xs (fun tag => indicator (evaluate .cnf rows (Sum.elim w tag))) := card_mass _ _
  change mass _ (fun w => card _ (fun tag => evaluate .cnf rows (Sum.elim w tag)))=_
  rw [mass_congr _ _ _ (fun w => convert _ w),mass_swap]
  exact mass_congr _ _ _ (fun tag => (card_mass _ _).symm)

theorem even_count : CountCubes.count (fun w : Fin 4 → Bool => decide (Even w))=8 := by
  decide +kernel

theorem total_uniform {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h))) (q : Nat)
    (uniform : Uniform rows q) : total rows=8*q := by
  have converted : ∀ w,completions rows w=q*indicator (decide (Even w)) := by
    intro w;rw [uniform w];by_cases even : Even w <;> simp [even,indicator]
  rw [total,mass_congr _ _ _ converted,mass_mul,← card_mass]
  change q*CountCubes.count (fun w : Fin 4 → Bool => decide (Even w))=8*q
  rw [even_count,Nat.mul_comm]

theorem total_capacity {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) : total rows≤4*2^h := by
  rw [total_swap]
  have bound := mass_le_const (CanonicalColumns.columns h).values _ 4 (fun tag _ => slice_capacity tag rows width correct)
  rw [CanonicalColumns.columns_length] at bound
  exact bound

theorem total_lower {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h))) (correct : Correct rows) : 8≤total rows := by
  have lower (w : Fin 4 → Bool) : indicator (decide (Even w))≤completions rows w := by
    by_cases even : Even w
    · have nonempty := (count_positive (fun tag => evaluate .cnf rows (Sum.elim w tag))).mpr (correct.2 w even)
      simpa [completions,indicator,even] using (Nat.succ_le_of_lt nonempty)
    · simp [indicator,even]
  have result := mass_le (CanonicalColumns.columns 4).values _ _ (fun w _ => lower w)
  rw [← card_mass] at result
  change CountCubes.count (fun w : Fin 4 → Bool => decide (Even w))≤total rows at result
  rw [even_count] at result
  exact result

theorem decision_helper_lower {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) : 1≤h := by
  have lower := total_lower rows correct
  have upper := total_capacity rows width correct
  cases h with | zero => simp at upper;omega | succ h => omega

theorem slice_count {H : Type} (tag : H → Bool) (rows : Formula (Sum (Fin 4) H))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) :
    CountCubes.count (evaluate .cnf (slice tag rows))=
      CountCubes.count (fun w => evaluate .cnf rows (Sum.elim w tag)) := by
  exact congrArg CountCubes.count (funext (slice_semantics tag rows width correct))

theorem saturation {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) (tight : total rows=4*2^h) :
    ∀ tag,CountCubes.count (evaluate .cnf (slice tag rows))=4 := by
  have combined := total_swap rows
  rw [tight] at combined
  have summed : mass (CanonicalColumns.columns h).values
      (fun tag => CountCubes.count (fun w => evaluate .cnf rows (Sum.elim w tag)))=
        4*(CanonicalColumns.columns h).values.length := by
    rw [CanonicalColumns.columns_length]
    exact combined.symm
  have every := mass_tight (CanonicalColumns.columns h).values _ 4
    (fun tag _ => slice_capacity tag rows width correct) summed
  intro tag
  rw [slice_count tag rows width correct]
  exact every tag ((CanonicalColumns.columns h).complete tag)

def hits {h : Nat} (row : List (Signed (Sum (Fin 4) (Fin h)))) : Nat :=
  CountCubes.count (fun tag => retained tag row)

theorem halves_one : ∀ i : Fin 1,∀ sign : Bool,
    CountCubes.count (fun tag : Fin 1 → Bool => !(tag i == sign))=1 := by decide +kernel

theorem halves_two : ∀ i : Fin 2,∀ sign : Bool,
    CountCubes.count (fun tag : Fin 2 → Bool => !(tag i == sign))=2 := by decide +kernel

theorem hits_bound {h : Nat} (row : List (Signed (Sum (Fin 4) (Fin h)))) (half : Nat)
    (halves : ∀ i : Fin h,∀ sign : Bool,CountCubes.count (fun tag : Fin h → Bool => !(tag i == sign))=half) :
    hits row≤half := by
  cases present : row.any isPrivate with
  | false =>
    have none : (fun tag => retained tag row)=(fun _ => false) := by funext tag;simp [retained,present]
    simp only [hits,none,CountCubes.count_false,Nat.zero_le]
  | true =>
    obtain ⟨l,member,selected⟩ := List.any_eq_true.mp present
    cases l with
    | mk v sign =>
      cases v with
      | inl i => simp [isPrivate] at selected
      | inr i =>
        have bound := CountCubes.count_mono (fun tag : Fin h → Bool => retained tag row)
          (fun tag => !(tag i == sign)) (by
            intro tag kept
            have no := (Bool.and_eq_true_iff.mp kept).2
            have noFixed : row.any (fixed tag)=false := by simpa using no
            have none := List.any_eq_false.mp noFixed ⟨.inr i,sign⟩ member
            simpa [fixed] using none)
        rw [halves i sign] at bound
        exact bound

theorem slice_length_sum {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h))) :
    mass (CanonicalColumns.columns h).values (fun tag => (slice tag rows).length)=mass rows hits := by
  rw [mass_congr _ _ _ (fun tag => slice_length tag rows)]
  change mass _ (fun tag => card rows (retained tag))=_
  rw [mass_congr _ _ _ (fun tag => card_mass rows (retained tag)),mass_swap]
  exact mass_congr _ _ _ (fun row => (card_mass _ _).symm)

theorem minimum_decision_exact (rows : Formula (Sum (Fin 4) (Fin 1)))
    (width : ∀ row∈rows,row.length≤3) (correct : Correct rows) : Uniform rows 1 := by
  have lower (w : Fin 4 → Bool) : indicator (decide (Even w))≤completions rows w := by
    by_cases even : Even w
    · have positive := (count_positive (fun tag => evaluate .cnf rows (Sum.elim w tag))).mpr (correct.2 w even)
      simpa [completions,indicator,even] using (Nat.succ_le_of_lt positive)
    · simp [indicator,even]
  have low := total_lower rows correct
  have high := total_capacity rows width correct
  have full : total rows=8 := by omega
  have indicatorMass : mass (CanonicalColumns.columns 4).values (fun w => indicator (decide (Even w)))=8 := by
    rw [← card_mass]
    exact even_count
  have equalMass : mass (CanonicalColumns.columns 4).values (fun w => indicator (decide (Even w)))=
      mass (CanonicalColumns.columns 4).values (completions rows) := indicatorMass.trans full.symm
  have same := mass_equal (CanonicalColumns.columns 4).values _ _ (fun w _ => lower w) equalMass
  intro w
  have point := same w ((CanonicalColumns.columns 4).complete w)
  by_cases even : Even w <;> simpa [indicator,even] using point.symm

theorem uniform_capacity {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (q : Nat) (positive : 0<q) (uniform : Uniform rows q) :
    2*q≤2^h := by
  have bound := total_capacity rows width (uniform_correct rows q positive uniform)
  rw [total_uniform rows q uniform] at bound
  omega

theorem helper_lower {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (q : Nat) (positive : 0<q) (uniform : Uniform rows q) : 1≤h := by
  have bound := uniform_capacity rows width q positive uniform
  cases h with | zero => simp at bound;omega | succ h => omega

theorem strict_helper_lower {h : Nat} (rows : Formula (Sum (Fin 4) (Fin h)))
    (width : ∀ row∈rows,row.length≤3) (q : Nat) (strict : 2≤q) (uniform : Uniform rows q) : 2≤h := by
  have bound := uniform_capacity rows width q (by omega) uniform
  cases h with
  | zero => simp at bound;omega
  | succ h => cases h with | zero => simp at bound;omega | succ h => omega

end NPFormal.ParitySlices
