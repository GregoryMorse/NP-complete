module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- The Collatz map: `v / 2` for even `v`, `3 v + 1` for odd `v`. -/
def collatzStep (v : Nat) : Nat := if v % 2 = 0 then v / 2 else 3 * v + 1

/-- The Collatz conjecture: iterating the map from any positive integer reaches 1
(`Nat.repeat f k v` is `f` applied `k` times to `v`). -/
def Collatz : Prop := ∀ n, 1 ≤ n → ∃ k, Nat.repeat collatzStep k n = 1

end ZC
