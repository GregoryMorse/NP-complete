import NPFormal.NumericILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.UnitRHSEqualityCore

/-- Two RHS-one inequalities force a unique auxiliary bit for every equality. -/
theorem characterization (S T : Int) (tag : Bool) :
    (S+(-T)*IntegerSums.bit tag≤0 ∧ -S+(T-1)*IntegerSums.bit tag≤ -1) ↔
      S=T ∧ tag=true := by
  cases tag <;> simp [IntegerSums.bit] <;> omega

theorem complement_fits (z : Int) (b : Nat) :
    SignedWidths.fits (-z-1) b ↔ SignedWidths.fits z b := by
  unfold SignedWidths.fits
  omega

theorem complement_width (z : Int) : SignedWidths.width (-z-1)=SignedWidths.width z := by
  apply Nat.le_antisymm
  · exact SignedWidths.minimum (-z-1) (SignedWidths.width z) (SignedWidths.positive z)
      ((complement_fits z _).mpr (SignedWidths.fits_width z))
  · exact SignedWidths.minimum z (SignedWidths.width (-z-1)) (SignedWidths.positive (-z-1))
      ((complement_fits z _).mp (SignedWidths.fits_width (-z-1)))

theorem helper_width (target : Int) : SignedWidths.width (target-1)=SignedWidths.width (-target) := by
  simpa only [Int.neg_neg] using complement_width (-target)

end NPFormal.UnitRHSEqualityCore
