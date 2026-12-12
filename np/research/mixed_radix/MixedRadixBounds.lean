import MixedSelectedSums
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MixedRadixBounds
open MixedRadix

theorem positive_digit {n : Nat} (radix digits : Fin n → Nat)
    (positive : ∀ i,0<radix i) (j : Fin n) (nonzero : 0<digits j) :
    0<value radix digits := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ n ih =>
    refine Fin.cases (fun h => ?_) (fun i h => ?_) j nonzero
    · exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)
    · have tail := ih (fun k => radix k.succ) (fun k => digits k.succ) (fun k => positive k.succ) i h
      exact Nat.lt_of_lt_of_le (Nat.mul_pos (positive 0) tail) (Nat.le_add_left _ _)

/-- The most significant differing digit decides the comparison when earlier
    digits of the smaller word fit their radices. -/
theorem last_lt {n : Nat} (radix left right : Fin (n+1) → Nat)
    (fit : ∀ i,left i<radix i) (higher : left (Fin.last n)<right (Fin.last n)) :
    value radix left<value radix right := by
  induction n with
  | zero => simpa [value] using higher
  | succ n ih =>
    let r := fun j : Fin (n+1) => radix j.succ
    let a := fun j : Fin (n+1) => left j.succ
    let b := fun j : Fin (n+1) => right j.succ
    have tail := ih r a b (fun j => fit j.succ) higher
    have step := Nat.mul_le_mul_left (radix 0) (Nat.succ_le_of_lt tail)
    rw [Nat.mul_succ] at step
    change left 0+radix 0*value r a < right 0+radix 0*value r b
    have head := fit 0
    omega

theorem last_lt_at {n : Nat} (radix left right : Fin n → Nat) (i : Fin n)
    (last : i.val+1=n) (fit : ∀ j,left j<radix j) (higher : left i<right i) :
    value radix left<value radix right := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have same : i=Fin.last n := Fin.ext (by have := Fin.val_last n; omega)
    rw [same] at higher
    exact last_lt radix left right fit higher

theorem twice_eq {n : Nat} (radix wanted selected anchor : Fin n → Nat)
    (each : ∀ i,wanted i+wanted i=selected i+anchor i) :
    2*value radix wanted = value radix selected+value radix anchor := by
  rw [Nat.two_mul,← MixedRadix.add,← MixedRadix.add]
  exact congrArg (value radix) (funext each)

theorem mass_true {n : Nat} (items : Fin n → Nat) :
    PartitionCore.mass items=PartitionCore.weight items (fun _ => true) := by
  simp [PartitionCore.mass,PartitionCore.weight,LinearPairs.naturalValue]

end NPFormal.MixedRadixBounds
