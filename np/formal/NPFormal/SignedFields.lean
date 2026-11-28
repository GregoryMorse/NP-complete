import NPFormal.SignedWidths
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SignedWidths

theorem zero_width : width 0=1 := by decide
theorem minus_one_width : width (-1)=1 := by decide
theorem one_width : width 1=2 := by
  change BinaryWidths.width 1+1=2
  rw [BinaryWidths.one]

theorem field_singleton (z : Int) : fieldWidth [z]=width z := by
  have positive := positive z
  change max (width z) 1=width z
  omega

theorem field_append (xs ys : List Int) : fieldWidth (xs++ys)=max (fieldWidth xs) (fieldWidth ys) := by
  induction xs with
  | nil =>
    have positive := field_positive ys
    change fieldWidth ys=max 1 (fieldWidth ys)
    omega
  | cons z xs ih =>
    change max (width z) (fieldWidth (xs++ys))=max (max (width z) (fieldWidth xs)) (fieldWidth ys)
    rw [ih,Nat.max_assoc]

theorem field_replicate (n : Nat) (z : Int) : fieldWidth (List.replicate n z)=if n=0 then 1 else width z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have positive := positive z
    simp only [List.replicate_succ,fieldWidth,ih,Nat.add_one_ne_zero,ite_false]
    split <;> omega

theorem field_subset (xs ys : List Int) (subset : ∀ z∈xs, z∈ys) : fieldWidth xs≤fieldWidth ys :=
  field_minimum xs _ (field_positive ys) (fun z member => field_fits ys z (subset z member))

theorem field_le (xs : List Int) (b : Nat) :
    fieldWidth xs≤b ↔ 1≤b ∧ ∀ z∈xs, width z≤b := by
  induction xs with
  | nil => simp [fieldWidth]
  | cons z xs ih =>
    simp only [fieldWidth,Nat.max_le,ih,List.forall_mem_cons]
    exact and_left_comm

theorem field_ternary (xs : List Int) (small : ∀ z∈xs, z= -1 ∨ z=0 ∨ z=1) :
    fieldWidth xs=if (1 : Int)∈xs then 2 else 1 := by
  by_cases positive : (1 : Int)∈xs
  · have upper : fieldWidth xs≤2 := (field_le xs 2).mpr ⟨by decide,by
      intro z member
      rcases small z member with neg | zero | one
      · rw [neg,minus_one_width]; decide
      · rw [zero,zero_width]; decide
      · rw [one,one_width]; exact Nat.le_refl _⟩
    have lower := ((field_le xs (fieldWidth xs)).mp (Nat.le_refl _)).2 1 positive
    rw [one_width] at lower
    rw [ite_eq_left positive]
    omega
  · have upper : fieldWidth xs≤1 := (field_le xs 1).mpr ⟨by decide,by
      intro z member
      rcases small z member with neg | zero | one
      · rw [neg,minus_one_width]; exact Nat.le_refl _
      · rw [zero,zero_width]; exact Nat.le_refl _
      · exact False.elim (positive (one ▸ member))⟩
    have lower := field_positive xs
    rw [ite_eq_right positive]
    omega

end NPFormal.SignedWidths
