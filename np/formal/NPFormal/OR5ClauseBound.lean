import NPFormal.OR5Signatures.S00
import NPFormal.OR5Signatures.S01
import NPFormal.OR5Signatures.S02
import NPFormal.OR5Signatures.S03
import NPFormal.OR5Signatures.S10
import NPFormal.OR5Signatures.S11
import NPFormal.OR5Signatures.S12
import NPFormal.OR5Signatures.S13
import NPFormal.OR5Signatures.S20
import NPFormal.OR5Signatures.S21
import NPFormal.OR5Signatures.S22
import NPFormal.OR5Signatures.S23
import NPFormal.OR5Signatures.S30
import NPFormal.OR5Signatures.S31
import NPFormal.OR5Signatures.S32
import NPFormal.OR5Signatures.S33

namespace NPFormal.ThreeClauseSpectrum
theorem four_cases (a : Fin 4) : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega

theorem excludes_positive_multiple_31 (a b : Fin 4) : Excluded a b := by
  rcases four_cases a with rfl | rfl | rfl | rfl <;>
    rcases four_cases b with rfl | rfl | rfl | rfl
  · exact OR5Signatures.S00.excluded
  · exact OR5Signatures.S01.excluded
  · exact OR5Signatures.S02.excluded
  · exact OR5Signatures.S03.excluded
  · exact OR5Signatures.S10.excluded
  · exact OR5Signatures.S11.excluded
  · exact OR5Signatures.S12.excluded
  · exact OR5Signatures.S13.excluded
  · exact OR5Signatures.S20.excluded
  · exact OR5Signatures.S21.excluded
  · exact OR5Signatures.S22.excluded
  · exact OR5Signatures.S23.excluded
  · exact OR5Signatures.S30.excluded
  · exact OR5Signatures.S31.excluded
  · exact OR5Signatures.S32.excluded
  · exact OR5Signatures.S33.excluded

/-- Multiplication by two is invertible modulo the odd count modulus. -/
theorem cancel_two (x : Int) (h : (2*x)%31=0) : x%31=0 := by omega

theorem cancel_power (n : Nat) (x : Int) : ((2:Int)^n*x)%31=0 → x%31=0 := by
  induction n with
  | zero => intro h; simpa using h
  | succ n ih =>
    intro h
    apply ih
    apply cancel_two
    simpa [Int.pow_succ,Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using h

/-- A positive admissible core cannot acquire divisibility from unused bits. -/
theorem unused_bits_obstruction (a b c ab ac bc t : Fin 4) (p q r : Bool)
    (valid : feasible a.val b.val c.val ab.val ac.val bc.val t.val)
    (hAB : ab.val=0 → p=true) (hAC : ac.val=0 → q=true) (hBC : bc.val=0 → r=true)
    (positive : 0 < value a.val b.val c.val ab.val ac.val bc.val t.val p q r) (f : Nat) :
    ((2:Int)^f * value a.val b.val c.val ab.val ac.val bc.val t.val p q r)%31 ≠ 0 := by
  intro h
  have hc := cancel_power f _ h
  have excluded := excludes_positive_multiple_31 a b c ab ac bc t p q r valid hAB hAC hBC
  omega

end NPFormal.ThreeClauseSpectrum
