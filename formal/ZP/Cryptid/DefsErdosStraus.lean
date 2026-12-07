module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- The Erdős–Straus conjecture: for every `n ≥ 2`, `4 / n = 1 / x + 1 / y + 1 / z` for some
positive integers `x, y, z` (with the denominators cleared). -/
def ErdosStraus : Prop :=
  ∀ n, 2 ≤ n → ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)

end ZC
