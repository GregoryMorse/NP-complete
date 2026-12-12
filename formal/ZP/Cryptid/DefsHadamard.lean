module

public import ZP.Cryptid.Defs

@[expose] public section

namespace ZC

/-- The agreement of two `±1` rows (`true` / `false` for the two signs): the number of equal
entries minus the number of different ones, i.e. their dot product. -/
def agree : List Bool → List Bool → Int
  | a :: s, b :: t => (if a = b then 1 else -1) + agree s t
  | _, _ => 0

/-- An `n × n` Hadamard matrix, given by its rows: pairwise orthogonal `±1` rows. -/
def IsHadamard (n : Nat) (M : List (List Bool)) : Prop :=
  M.length = n ∧ (∀ r ∈ M, r.length = n) ∧ M.Pairwise fun r s => agree r s = 0

/-- The Hadamard conjecture: every order `4k` (`k ≥ 1`) has a Hadamard matrix. -/
def Hadamard : Prop := ∀ k, ∃ M, IsHadamard (4 * (k + 1)) M

end ZC
