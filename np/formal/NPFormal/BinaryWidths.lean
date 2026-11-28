import NPFormal.ORRecurrence
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.BinaryWidths

/-- The smallest positive unsigned field width; zero still occupies one bit. -/
def width (n : Nat) : Nat := if n=0 then 1 else (ORRecurrence.digits n).length+1

theorem positive (n : Nat) : 0<width n := by unfold width; split <;> omega

theorem fits (n : Nat) : n<2^(width n) := by
  by_cases zero : n=0
  · subst n; decide
  · have depth := ORRecurrence.depth_range (ORRecurrence.digits n)
    rw [ORRecurrence.digits_value n (by omega)] at depth
    simpa only [width,ite_eq_right zero] using depth.2

theorem lower_power (n : Nat) (nonzero : n≠0) : 2^(width n-1)≤n := by
  have depth := ORRecurrence.depth_range (ORRecurrence.digits n)
  rw [ORRecurrence.digits_value n (by omega)] at depth
  simpa only [width,ite_eq_right nonzero,Nat.add_sub_cancel] using depth.1

theorem minimum (n b : Nat) (positive : 0<b) (capacity : n<2^b) : width n≤b := by
  by_cases zero : n=0
  · simp only [width,zero,ite_true]
    omega
  · have lower := lower_power n zero
    by_cases enough : width n≤b
    · exact enough
    · have power : 2^b≤2^(width n-1) := Nat.pow_le_pow_right (by decide : 1≤2) (by omega)
      omega

theorem unique (n b : Nat) (positive : 0<b) (capacity : n<2^b)
    (smallest : ∀ c, 0<c → n<2^c → b≤c) : width n=b := by
  have left := minimum n b positive capacity
  have right := smallest (width n) (BinaryWidths.positive n) (fits n)
  omega

theorem zero : width 0=1 := by decide
theorem one : width 1=1 := by simp [width,ORRecurrence.digits]
theorem two : width 2=2 := by simp [width,ORRecurrence.digits]

end NPFormal.BinaryWidths
