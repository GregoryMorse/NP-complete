import NPFormal.Hamiltonian.PathCycleProbes
import NPFormal.Hamiltonian.PathCycleCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PathCycleSemantics
open HamiltonianBounds

def selectedProblem : Problem where
  Instance := HamiltonianVariants.Instance
  Witness g := problem.Witness g.graph
  valid g := problem.valid g.graph

def selectedOutput (g : HamiltonianVariants.Instance) : HamiltonianEncoding.Instance :=
  if minimumOrder g.graph.directed≤g.graph.n+1 then
    withAttachments g.graph (selectedMasks g.graph).1 (selectedMasks g.graph).2
  else constant g.graph.directed

def selectedReduction : ParsimoniousReduction selectedProblem HamiltonianEncoding.problem where
  map := selectedOutput
  witnesses g := by
    unfold selectedOutput
    split
    · exact selectedWitnesses g (by assumption)
    · exact tinyWitnesses g.graph (by assumption)

theorem selected_parameters (g : HamiltonianVariants.Instance) :
    let t := selectedOutput g
    let masks := selectedMasks g.graph
    t.directed=g.graph.directed ∧
    t.n=(if minimumOrder g.graph.directed≤g.graph.n+1 then g.graph.n+1 else minimumOrder g.graph.directed) ∧
    (g.graph.directed=true → (arcs t.adjacent).length=
      if 0<g.graph.n then (arcs g.graph.adjacent).length+maskSize masks.1+maskSize masks.2 else 2) ∧
    (g.graph.directed=false → (FiniteGraphCounts.edges t.adjacent).length=
      if 2≤g.graph.n then (FiniteGraphCounts.edges g.graph.adjacent).length+maskSize masks.1 else 3) := by
  dsimp only
  by_cases enough : minimumOrder g.graph.directed≤g.graph.n+1
  · rw [selectedOutput,ite_eq_left enough]
    refine ⟨rfl,(ite_eq_left enough).symm,?_,?_⟩
    · intro directed
      have positive : 0<g.graph.n := by simp [minimumOrder,directed] at enough; omega
      rw [ite_eq_left positive]
      exact masked_arcs _ _ _
    · intro undirected
      have positive : 2≤g.graph.n := by simp [minimumOrder,undirected] at enough; omega
      rw [ite_eq_left positive]
      simpa [withAttachments,selectedMasks,undirected] using
        masked_edges g.graph.adjacent (g.symmetric undirected) (undirectedMask g.graph)
  · rw [selectedOutput,ite_eq_right enough]
    refine ⟨rfl,(ite_eq_right enough).symm,?_,?_⟩
    · intro directed
      have small : ¬0<g.graph.n := by simp [minimumOrder,directed] at enough; omega
      rw [ite_eq_right small,directed]
      decide
    · intro undirected
      have small : ¬2≤g.graph.n := by simp [minimumOrder,undirected] at enough; omega
      rw [ite_eq_right small,undirected]
      decide

theorem mask_size_at_most {n : Nat} (mask : Fin n → Bool) : maskSize mask≤n := by
  have subset : ((List.finRange n).filter mask).Sublist (List.finRange n) := List.filter_sublist
  simpa only [maskSize,List.length_finRange] using subset.length_le

theorem selected_size_dominance (g : HamiltonianVariants.Instance) :
    let t := selectedOutput g
    let reference := output g.graph
    t.n=reference.n ∧
      (g.graph.directed=true → (arcs t.adjacent).length≤(arcs reference.adjacent).length) ∧
      (g.graph.directed=false →
        (FiniteGraphCounts.edges t.adjacent).length≤(FiniteGraphCounts.edges reference.adjacent).length) := by
  dsimp only
  have compact := selected_parameters g
  have base := parameters g.graph g.symmetric
  refine ⟨compact.2.1.trans base.2.1.symm,?_,?_⟩
  · intro directed
    rw [compact.2.2.1 directed,base.2.2.1 directed]
    have out := mask_size_at_most (selectedMasks g.graph).1
    have inc := mask_size_at_most (selectedMasks g.graph).2
    split <;> omega
  · intro undirected
    rw [compact.2.2.2 undirected,base.2.2.2 undirected]
    have attached := mask_size_at_most (selectedMasks g.graph).1
    split <;> omega

end NPFormal.PathCycleSemantics
