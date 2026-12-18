import Std

set_option autoImplicit false
set_option warningAsError true

/-! Counting assignments when a checked witness centers a system on zero.
Each occurrence in a block is the output for one local assignment. Equal
outputs at different positions represent distinct choices. Disjoint blocks
combine by Cartesian product. The injectivity hypothesis is supplied in the
application by the rank check, which is not part of this theorem. -/

namespace NPFormal.BlockMultiplicity

def assignments : List (List Bool) → List (List Bool)
  | [] => [[]]
  | b :: bs => b.flatMap fun x => (assignments bs).map (x :: ·)

def zero : List Bool → Bool
  | [] => true
  | x :: xs => !x && zero xs

theorem assignment_length (bs : List (List Bool)) (xs : List Bool)
    (member : xs ∈ assignments bs) : xs.length = bs.length := by
  induction bs generalizing xs with
  | nil =>
    simp [assignments] at member
    simp [member]
  | cons b bs ih =>
    simp only [assignments, List.mem_flatMap, List.mem_map] at member
    obtain ⟨_, _, ys, h, rfl⟩ := member
    simp [ih ys h]

theorem zero_iff (xs : List Bool) :
    zero xs = true ↔ xs = List.replicate xs.length false := by
  induction xs with
  | nil => simp [zero]
  | cons x xs ih =>
    cases x <;> simp [zero, ih, List.replicate_succ]

theorem extend_count (b : List Bool) (tail : List (List Bool)) :
    ((b.flatMap fun x => tail.map (x :: ·)).filter zero).length =
      b.count false * (tail.filter zero).length := by
  induction b with
  | nil => simp
  | cons x b ih =>
    cases x <;> simp [List.filter_map, Function.comp_def, zero, ih, Nat.add_mul, Nat.add_comm]

theorem zero_count (bs : List (List Bool)) :
    ((assignments bs).filter zero).length = (bs.map (fun b => b.count false)).prod := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [assignments, extend_count, ih]
    rfl

/-- An injective map on block values fixes the centered vector.
The total count is the product of the local preimage sizes. -/
theorem count_exact {α : Type} (bs : List (List Bool)) (f : List Bool → α)
    (accept : List Bool → Bool)
    (correct : ∀ x ∈ assignments bs,
      accept x = true ↔ f x = f (List.replicate bs.length false))
    (inj : ∀ x y, x.length = bs.length → y.length = bs.length → f x = f y → x = y) :
    ((assignments bs).filter accept).length = (bs.map (fun b => b.count false)).prod := by
  rw [← zero_count]
  congr 1
  apply List.filter_congr
  intro xs h
  have len := assignment_length bs xs h
  apply Bool.eq_iff_iff.mpr
  rw [correct xs h, zero_iff, len]
  exact ⟨inj _ _ len (by simp), congrArg f⟩

end NPFormal.BlockMultiplicity
