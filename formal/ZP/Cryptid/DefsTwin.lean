module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- There are infinitely many twin primes. -/
def TwinPrimes : Prop := ∀ n, ∃ p, n ≤ p ∧ IsPrime p ∧ IsPrime (p + 2)

end ZC
