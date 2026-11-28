import NPFormal.Numeric.BooleanBranches
import NPFormal.Numeric.SelectedSums
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SubsetCoefficients

/-- Coefficient of the indexed product of factors (1 + X^a).
Negative targets permit a single recurrence even on impossible branches. -/
def coefficient : List Nat → Int → Nat
  | [], target => if target = 0 then 1 else 0
  | a :: rest, target => coefficient rest target + coefficient rest (target - a)

theorem count_eq {n : Nat} (items : Fin n → Nat) (target : Int) :
    CountCubes.count (fun w => decide ((PartitionCore.weight items w : Int) = target)) =
      coefficient ((List.finRange n).map items) target := by
  induction n generalizing target with
  | zero =>
    by_cases zero : target = 0
    · simp [CountCubes.count, CanonicalColumns.columns, PartitionCore.weight,
        LinearPairs.naturalValue, coefficient, zero]
    · have nonzero : (0 : Int) ≠ target := Ne.symm zero
      simp [CountCubes.count, CanonicalColumns.columns, PartitionCore.weight,
        LinearPairs.naturalValue, coefficient, zero, nonzero]
  | succ n ih =>
    rw [BooleanBranches.count_head]
    let tail : Fin n → Nat := fun i => items i.succ
    have first : (fun w => decide ((PartitionCore.weight items (Fin.cases false w) : Int) = target)) =
        (fun w => decide ((PartitionCore.weight tail w : Int) = target)) := by
      funext w
      rw [PartitionCore.weight_cons]
      simp [tail]
    have last : (fun w => decide ((PartitionCore.weight items (Fin.cases true w) : Int) = target)) =
        (fun w => decide ((PartitionCore.weight tail w : Int) = target - (items 0 : Int))) := by
      funext w
      rw [PartitionCore.weight_cons]
      apply Bool.eq_iff_iff.mpr
      simp only [ite_true, Int.natCast_add, decide_eq_true_eq]
      change (items 0 : Int) + (PartitionCore.weight tail w : Int) = target ↔ _
      omega
    rw [first, last, ih, ih]
    simp [List.finRange_succ, List.map_map, Function.comp_def, coefficient, tail]

theorem perm {left right : List Nat} (h : left.Perm right) (target : Int) :
    coefficient left target = coefficient right target := by
  induction h generalizing target with
  | nil => rfl
  | cons a _ ih => simp only [coefficient, ih]
  | swap a b rest =>
    simp only [coefficient]
    have commute : target - (a : Int) - (b : Int) = target - (b : Int) - (a : Int) := by omega
    rw [commute]
    omega
  | trans _ _ ihLeft ihRight => exact (ihLeft target).trans (ihRight target)

def rawCount (items : List Nat) : Nat :=
  if items.sum % 2 = 0 then coefficient items (items.sum / 2 : Nat) else 0

theorem rawCount_perm {left right : List Nat} (h : left.Perm right) :
    rawCount left = rawCount right := by
  unfold rawCount
  rw [SelectedSums.permutation_mass h]
  rw [perm h]

theorem rawCount_eq {n : Nat} (items : Fin n → Nat) :
    CountCubes.count (PartitionCore.raw items) = rawCount ((List.finRange n).map items) := by
  unfold rawCount
  change _ = if PartitionCore.mass items % 2 = 0 then
    coefficient ((List.finRange n).map items) (PartitionCore.mass items / 2 : Nat) else 0
  split
  · rename_i even
    have predicate : PartitionCore.raw items = fun w =>
        decide ((PartitionCore.weight items w : Int) = (PartitionCore.mass items / 2 : Nat)) := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp only [PartitionCore.raw, decide_eq_true_eq, Int.natCast_inj]
      omega
    rw [predicate, count_eq]
  · rename_i odd
    apply (BooleanBranches.count_zero_iff _).mpr
    intro w accepted
    have balanced : 2 * PartitionCore.weight items w = PartitionCore.mass items := of_decide_eq_true accepted
    omega

theorem normalized_count_eq {n : Nat} (items : Fin (n+1) → Nat) :
    CountCubes.count (PartitionCore.truth items) = rawCount ((List.finRange (n+1)).map items) / 2 := by
  rw [← rawCount_eq, PartitionCore.raw_count]
  omega

end NPFormal.SubsetCoefficients
