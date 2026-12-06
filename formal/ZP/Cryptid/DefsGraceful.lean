module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- A tree on the vertices `0, …, n - 1`, as a parent array: every vertex `i ≥ 1` is joined to its
parent `p i < i`. Every tree on `n` vertices is one of these after renumbering its vertices (in
breadth-first order from any root, say). -/
def IsTree (n : Nat) (p : Nat → Nat) : Prop := ∀ i, 0 < i → i < n → p i < i

/-- A graceful labeling `L` of that tree: distinct labels `L i < n`, and distinct edge labels
`|L i - L (p i)|` over its `n - 1` edges `{i, p i}`. -/
def IsGraceful (n : Nat) (p L : Nat → Nat) : Prop :=
  (∀ i, i < n → L i < n) ∧ (∀ i j, i < n → j < n → L i = L j → i = j) ∧
  ∀ i j, 0 < i → i < n → 0 < j → j < n →
    max (L i) (L (p i)) - min (L i) (L (p i)) = max (L j) (L (p j)) - min (L j) (L (p j)) → i = j

/-- The graceful tree conjecture (Ringel–Kotzig): every tree has a graceful labeling. -/
def Graceful : Prop := ∀ n p, IsTree n p → ∃ L, IsGraceful n p L

end ZC
