module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- The binomial coefficient `C(n, k)`, by Pascal's rule (core Lean has no `Nat.choose`). -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

/-- Singmaster's conjecture: the number of times a value `a ≥ 2` occurs in Pascal's triangle is
bounded. Some `B` bounds every list of distinct positions `(n, k)`, `k ≤ n`, that hold `a`. -/
def Singmaster : Prop :=
  ∃ B, ∀ a, 2 ≤ a → ∀ S : List (Nat × Nat), S.Nodup →
    (∀ p ∈ S, p.2 ≤ p.1 ∧ choose p.1 p.2 = a) → S.length ≤ B

end ZC
