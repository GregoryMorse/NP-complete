import NPFormal.SubsetSignatures
import NPFormal.Testing.GraphCases
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.Testing.SubsetCases
open SubsetDuality

def validDecision (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) : Decidable (valid kind p w) := by
  cases kind <;> unfold valid
  · unfold VertexSubsets.independent; infer_instance
  · unfold VertexSubsets.cover; infer_instance
  · unfold VertexSubsets.clique; infer_instance

def values (n u : Nat) : Fin n → Bool := fun i => u/2^i.val%2==1

def codes {n : Nat} (w : Fin n → Bool) : List Bool := (List.finRange n).map w

def cachedGraph (g : SymmetricGraphs.Instance) : SymmetricGraphs.Instance :=
  let table : Vector (Vector Bool g.n) g.n := Vector.ofFn (fun u => Vector.ofFn (g.adjacent u))
  ⟨g.n,fun u v => table[u.val][v.val],by
    intro u v
    dsimp only [table]
    simpa only [Vector.getElem_ofFn] using g.symmetric u v⟩

theorem cached_adjacent (g : SymmetricGraphs.Instance) (u v : Fin g.n) :
    (cachedGraph g).adjacent u v=g.adjacent u v := by
  simp only [cachedGraph,Vector.getElem_ofFn]

def graph (n mask : Nat) : SymmetricGraphs.Instance :=
  cachedGraph ⟨n,(GraphCases.graph n false mask).adjacent,GraphCases.graph_symmetric n mask⟩

end NPFormal.Testing.SubsetCases
