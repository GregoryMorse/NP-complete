import RankedILPActive

/- Exact packed fields and nonzero count for the signed interval rows. -/

namespace NPFormal.RankedILPFields

open RankedILPActive RankedILPWords BinaryILP

def signed (d : Nat) : Fin (width d) → Int :=
  BooleanSwitch.switchedCoefficient place (bits (width d) (d-1))

private theorem width_positive {d : Nat} (large : 1 < d) : 0 < width d := by
  simp [OrdinalBits.width, Nat.not_le_of_lt large]

private def top (d : Nat) (large : 1 < d) : Fin (width d) :=
  ⟨width d-1, by have pos := width_positive large; omega⟩

private theorem cap_has_top {d : Nat} (large : 1 < d) : bits (width d) (d-1) (top d large) = true := by
  have index : width d-1 = (d-1).log2 := by simp [OrdinalBits.width, Nat.not_le_of_lt large]
  change (d-1).testBit (width d-1) = true
  rw [index]
  exact Nat.testBit_log2 (by omega)

theorem signed_fits {d : Nat} (large : 1 < d) (i : Fin (width d)) : SignedWidths.fits (signed d i) (width d) := by
  have bpos := width_positive large
  have fit := i.isLt
  have power := Nat.two_pow_pos (width d-1)
  cases flag : bits (width d) (d-1) i with
  | false =>
    have below : i.val < width d-1 := by
      by_cases last : i.val = width d-1
      · have equal : i = top d large := Fin.ext last
        have high := cap_has_top large
        rw [← equal, flag] at high
        cases high
      · omega
    have small : 2^i.val < 2^(width d-1) :=
      Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) below
    simp only [signed, BooleanSwitch.switchedCoefficient, flag, Bool.false_eq_true, ite_false, place, SignedWidths.fits]
    have atLeast : (0 : Int) ≤ Int.ofNat (2^i.val) := Int.ofNat_le.mpr (Nat.zero_le _)
    have capPositive : (0 : Int) < Int.ofNat (2^(width d-1)) := Int.ofNat_lt.mpr power
    exact ⟨by omega, Int.ofNat_lt.mpr small⟩
  | true =>
    have le : i.val ≤ width d-1 := by omega
    have fits : 2^i.val ≤ 2^(width d-1) :=
      Nat.pow_le_pow_right (by decide : 1 ≤ (2 : Nat)) le
    simp only [signed, BooleanSwitch.switchedCoefficient, flag, ite_true, place, SignedWidths.fits]
    have atLeast : (0 : Int) ≤ Int.ofNat (2^i.val) := Int.ofNat_le.mpr (Nat.zero_le _)
    have capPositive : (0 : Int) < Int.ofNat (2^(width d-1)) := Int.ofNat_lt.mpr power
    have ordered : Int.ofNat (2^i.val) ≤ Int.ofNat (2^(width d-1)) := Int.ofNat_le.mpr fits
    omega

theorem signed_width {d : Nat} (large : 1 < d) :
    SignedWidths.fieldWidth ((List.finRange (width d)).map (signed d)) = width d := by
  let coefficients := (List.finRange (width d)).map (signed d)
  let field := SignedWidths.fieldWidth coefficients
  change field = width d
  apply Nat.le_antisymm
  · apply SignedWidths.field_minimum _ _ (width_positive large)
    intro z hz
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
    exact signed_fits large i
  · have member : signed d (top d large) ∈ coefficients :=
      List.mem_map.mpr ⟨top d large, List.mem_finRange _, rfl⟩
    have fit : SignedWidths.fits (signed d (top d large)) field := SignedWidths.field_fits _ _ member
    have value : signed d (top d large) = -(Int.ofNat (2^(width d-1))) := by
      unfold signed BooleanSwitch.switchedCoefficient
      rw [ite_eq_left (cap_has_top large)] <;> rfl
    rw [value] at fit
    have bound : 2^(width d-1) ≤ 2^(field-1) := by
      change -(Int.ofNat (2^(field-1))) ≤ -(Int.ofNat (2^(width d-1))) ∧ _ at fit
      simp only [Int.ofNat_eq_natCast] at fit
      omega
    apply Nat.le_of_not_gt
    intro smaller
    have pos : 0 < field := SignedWidths.field_positive _
    have exp : field-1 < width d-1 := by omega
    have less : 2^(field-1) < 2^(width d-1) :=
      Nat.pow_lt_pow_right (by decide : 1 < (2 : Nat)) exp
    exact Nat.not_lt_of_ge bound less

private theorem field_one (xs : List Int) (small : ∀ z ∈ xs, z = 0 ∨ z = -1) :
    SignedWidths.fieldWidth xs = 1 := by
  apply Nat.le_antisymm
  · apply SignedWidths.field_minimum _ _ (by decide)
    intro z hz
    rcases small z hz with rfl | rfl <;> decide
  · exact SignedWidths.field_positive _

def coefficientWidth (d : Nat) : Nat :=
  if d = 1 then 1 else if d = 2^(width d)-1 then 1 else width d

private theorem layout_rows (d : Nat) (positive : 0 < d) :
    (show List (Row (width d)) from (emit d).rows) = if d = 1 then []
      else if d = 2^(width d)-1 then [⟨fun _ => -1, -1⟩]
      else [⟨BooleanSwitch.switchedCoefficient place (bits (width d) (d-1)), 0⟩] :=
  rows_format d positive

theorem coefficient_bits (d : Nat) (positive : 0 < d) :
    (emit d).coefficientBits = coefficientWidth d := by
  refine (congrArg (fun rows : List (Row (width d)) => SignedWidths.fieldWidth (coefficientData (width d) rows))
    (layout_rows d positive)).trans ?_
  by_cases one : d = 1
  · simp [one, coefficientWidth, coefficientData, List.flatMap_nil, SignedWidths.fieldWidth] <;> rfl
  · by_cases mersenne : d = 2^(width d)-1
    · rw [ite_eq_right one, ite_eq_left mersenne, coefficientWidth, ite_eq_right one, ite_eq_left mersenne]
      apply field_one
      intro z mem
      obtain ⟨row, present, i, value⟩ := (coefficient_member _ _).mp mem
      have equal := List.mem_singleton.mp present
      subst row
      exact Or.inr value.symm
    · rw [ite_eq_right one, ite_eq_right mersenne, coefficientWidth, ite_eq_right one, ite_eq_right mersenne]
      have large : 1 < d := Nat.lt_of_le_of_ne positive (Ne.symm one)
      simpa [coefficientData, List.flatMap_cons, List.flatMap_nil, signed] using (signed_width large)

theorem rhs_bits (d : Nat) (positive : 0 < d) : (emit d).rhsBits = 1 := by
  refine (congrArg (fun rows : List (Row (width d)) => SignedWidths.fieldWidth (rhsData rows))
    (layout_rows d positive)).trans ?_
  by_cases one : d = 1
  · simp [one, rhsData, SignedWidths.fieldWidth]
  · by_cases mersenne : d = 2^(width d)-1
    · simp [ite_eq_right one, ite_eq_left mersenne, rhsData, SignedWidths.fieldWidth] <;> decide
    · simp [ite_eq_right one, ite_eq_right mersenne, rhsData, SignedWidths.fieldWidth] <;> decide

theorem row_count (d : Nat) (positive : 0 < d) : (emit d).rows.length = if d = 1 then 0 else 1 := by
  refine (congrArg (fun rows : List (Row (width d)) => rows.length)
    (layout_rows d positive)).trans ?_
  by_cases one : d = 1
  · simp [one]
  · by_cases mersenne : d = 2^(width d)-1
    · simp [ite_eq_right one, ite_eq_left mersenne]
    · simp [ite_eq_right one, ite_eq_right mersenne]

theorem active_nonzeros (d : Nat) (positive : 0 < d) : nonzeros (emit d) = width d := by
  refine (congrArg (fun rows : List (Row (width d)) => (rows.map (@rowNonzeros (width d))).sum)
    (layout_rows d positive)).trans ?_
  by_cases one : d = 1
  · simp [one, OrdinalBits.width] <;> rfl
  · by_cases mersenne : d = 2^(width d)-1
    · simp [ite_eq_right one, ite_eq_left mersenne, rowNonzeros]
      rw [List.filter_eq_self.mpr (fun _ _ => rfl), List.length_finRange]
    · have nz (i : Fin (width d)) :
          BooleanSwitch.switchedCoefficient place (bits (width d) (d-1)) i ≠ 0 := by
        apply (BooleanSwitch.coefficient_nonzero _ _ _).mpr
        have power := Nat.two_pow_pos i.val
        change Int.ofNat (2^i.val) ≠ 0
        simp only [Int.ofNat_eq_natCast]
        omega
      simp [ite_eq_right one, ite_eq_right mersenne, rowNonzeros]
      rw [List.filter_eq_self.mpr (fun i _ => by simp [nz i]), List.length_finRange]

end NPFormal.RankedILPFields
