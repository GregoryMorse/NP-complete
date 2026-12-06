module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- `0^k + 1^k + ⋯ + (m - 1)^k` (for `k ≥ 1` the sum `1^k + ⋯ + (m - 1)^k`). -/
def powSum : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, k => powSum m k + m ^ k

/-- The Erdős–Moser conjecture, for exponents `k ≥ 2`: `1^k + 2^k + ⋯ + (m - 1)^k = m^k` has no
solution (the only solution with `k ≥ 1` is `1 + 2 = 3`). -/
def ErdosMoser : Prop :=
  ∀ m k, 0 < m → 2 ≤ k → powSum m k ≠ m ^ k

end ZC
