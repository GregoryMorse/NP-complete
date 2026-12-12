module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

instance (p : Nat) : Decidable (IsPrime p) :=
  inferInstanceAs (Decidable (2 ≤ p ∧ ∀ d, d < p → 2 ≤ d → p % d ≠ 0))

/-- The primes below `n`, in increasing order. -/
def primesBelow (n : Nat) : List Nat := (List.range n).filter fun p => decide (IsPrime p)

/-- `|a - b|`. -/
def absDiff (a b : Nat) : Nat := a - b + (b - a)

/-- The absolute differences of consecutive entries. -/
def diffs : List Nat → List Nat
  | a :: b :: t => absDiff b a :: diffs (b :: t)
  | _ => []

/-- The `k`-th difference row of `l` (row `0` is `l`). -/
def diffRow (l : List Nat) : Nat → List Nat
  | 0 => l
  | k + 1 => diffs (diffRow l k)

/-- Gilbreath's conjecture: every difference row of the primes after the first starts with `1`.
Row `k` of the primes below `n` is the start of row `k` of all the primes. -/
def Gilbreath : Prop :=
  ∀ n k, 1 ≤ k → k < (primesBelow n).length → (diffRow (primesBelow n) k).head? = some 1

end ZC
