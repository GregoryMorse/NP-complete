module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- `n` is a perfect square. -/
def IsSquare (n : Nat) : Prop := ∃ r, r * r = n

/-- No perfect cuboid exists: no positive integers `a, b, c` make the face diagonals
`a² + b²`, `a² + c²`, `b² + c²` and the space diagonal `a² + b² + c²` all perfect squares. -/
def NoPerfectCuboid : Prop :=
  ∀ a b c, 0 < a → 0 < b → 0 < c →
    ¬ (IsSquare (a * a + b * b) ∧ IsSquare (a * a + c * c) ∧ IsSquare (b * b + c * c) ∧
      IsSquare (a * a + b * b + c * c))

end ZC
