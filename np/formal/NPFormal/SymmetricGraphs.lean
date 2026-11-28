import NPFormal.HamiltonianEncoding
set_option autoImplicit false

namespace NPFormal.SymmetricGraphs
open PermutationMatrix

structure Instance where
  n : Nat
  adjacent : Fin n → Fin n → Bool
  symmetric : ∀ u v, adjacent u v=adjacent v u

def graph (g : Instance) : HamiltonianEncoding.Instance := ⟨g.n,false,g.adjacent⟩

def problem : Problem where
  Instance := Instance
  Witness g := Permutation g.n
  valid g p := HamiltonianEncoding.accepts (graph g) p

end NPFormal.SymmetricGraphs
