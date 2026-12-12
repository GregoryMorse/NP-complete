module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- Beal's conjecture: `A^x + B^y = C^z` with `x, y, z ≥ 3` forces a common factor of `A` and `B`
(and then of `C`). `A, B ≥ 2`: with `A = 1` or `B = 1` the equation `1 + B^y = C^z` has no
solution with `y, z ≥ 3` (Mihăilescu's theorem, not used here), so this is the conjecture. -/
def Beal : Prop :=
  ∀ A B C x y z, 2 ≤ A → 2 ≤ B → 3 ≤ x → 3 ≤ y → 3 ≤ z → A ^ x + B ^ y = C ^ z → Nat.gcd A B ≠ 1

end ZC
