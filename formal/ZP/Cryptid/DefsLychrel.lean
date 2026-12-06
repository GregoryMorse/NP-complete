module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- Decimal digits of `x`, least significant first (`[]` for `0`), with fuel `f`. -/
def digitsF : Nat → Nat → List Nat
  | 0, _ => []
  | f + 1, x => if x = 0 then [] else x % 10 :: digitsF f (x / 10)

/-- Decimal digits of `x`, least significant first (fuel `x` suffices, as `x / 10 < x`). -/
def digits (x : Nat) : List Nat := digitsF x x

/-- The number with decimal digits `ds`, least significant first. -/
def ofDigits : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * ofDigits ds

/-- One reverse-and-add step: `x + rev x`. -/
def revAdd (x : Nat) : Nat := x + ofDigits (digits x).reverse

/-- `x` after `n` reverse-and-add steps. -/
def revAddIter : Nat → Nat → Nat
  | 0, x => x
  | n + 1, x => revAddIter n (revAdd x)

/-- 196 is a Lychrel number: no number on its reverse-and-add trajectory (196 itself included)
is a palindrome. -/
def Lychrel196 : Prop := ∀ n, digits (revAddIter n 196) ≠ (digits (revAddIter n 196)).reverse

end ZC
