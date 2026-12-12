module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- There are infinitely many Mersenne primes `2 ^ p - 1`. -/
def MersennePrimes : Prop := ∀ n, ∃ p, n ≤ p ∧ IsPrime (2 ^ p - 1)

end ZC
