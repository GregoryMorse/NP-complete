import H07Selection
import FixedCyclePaths
import SplitArcTape

namespace NPFormal.H07DirectedPaths

private theorem low_directed (g : SymmetricGraphs.Instance) (out : H07Frontend.Output g)
    (selected : H07Frontend.compile g = some out) : out.target.directed = true := by
  unfold H07Frontend.compile at selected
  split at selected
  · dsimp only at selected
    split at selected <;> cases selected <;> rfl
  · cases selected
    rfl

theorem selected_directed {n : Nat} (edges : List (Fin n × Fin n)) :
    (H07Complete.target edges).directed = true := by
  cases branch : H07Frontend.compile (H07Complete.input edges) with
  | some out =>
    rw [H07Complete.target_of_low edges out branch]
    exact low_directed _ _ branch
  | none =>
    have large : 3 ≤ n := by
      by_cases enough : 3 ≤ n
      · exact enough
      · have tooSmall : ¬3 ≤ (H07Complete.input edges).n := enough
        simp only [H07Frontend.compile, dite_eq_right tooSmall] at branch
        contradiction
    cases n with
    | zero => omega
    | succ k =>
      rw [H07Complete.target_of_selector edges (by omega) branch]
      rfl

def directedView (g : HamiltonianEncoding.Instance) : DirectedSplit.Instance :=
  ⟨g.n,g.adjacent⟩

def viewWitnesses (g : HamiltonianEncoding.Instance) (directed : g.directed = true) :
    WitnessEquiv (Solutions HamiltonianEncoding.problem g) (Solutions DirectedSplit.problem (directedView g)) := by
  cases g with
  | mk n flag adjacency =>
    change flag = true at directed
    subst flag
    exact ⟨fun x => ⟨x.val,x.property⟩, fun x => ⟨x.val,x.property⟩, fun _ => rfl, fun _ => rfl⟩

def cycle {n : Nat} (edges : List (Fin n × Fin n)) : DirectedSplit.Instance :=
  directedView (H07Complete.target edges)

abbrev SourceSolutions {n : Nat} (edges : List (Fin n × Fin n)) :=
  Solutions SymmetricGraphs.problem (H07Complete.input edges)

noncomputable def cycleWitnesses {n : Nat} (edges : List (Fin n × Fin n)) :
    WitnessEquiv (SourceSolutions edges) (Solutions DirectedSplit.problem (cycle edges)) :=
  (H07Complete.witnesses edges).trans (viewWitnesses (H07Complete.target edges) (selected_directed edges))

def plainTarget {n : Nat} (edges : List (Fin n × Fin n)) : HamiltonianEncoding.Instance :=
  DirectedCyclePaths.graph (cycle edges)

def fixedTarget {n : Nat} (edges : List (Fin n × Fin n)) : FixedCyclePaths.Instance :=
  FixedCyclePaths.target (cycle edges)

theorem shared_graph {n : Nat} (edges : List (Fin n × Fin n)) :
    (fixedTarget edges).graph = plainTarget edges := rfl

noncomputable def plainWitnesses {n : Nat} (edges : List (Fin n × Fin n)) :
    WitnessEquiv (SourceSolutions edges) (Solutions PathCycleSemantics.problem (plainTarget edges)) :=
  (cycleWitnesses edges).trans (DirectedCyclePaths.pathWitnesses (cycle edges))

noncomputable def fixedWitnesses {n : Nat} (edges : List (Fin n × Fin n)) :
    WitnessEquiv (SourceSolutions edges) (Solutions FixedCyclePaths.problem (fixedTarget edges)) :=
  (cycleWitnesses edges).trans (FixedCyclePaths.witnesses (cycle edges))

theorem exact_count {n : Nat} (edges : List (Fin n × Fin n))
    [BEq (SourceSolutions edges)] [LawfulBEq (SourceSolutions edges)]
    [BEq (Solutions PathCycleSemantics.problem (plainTarget edges))]
    [LawfulBEq (Solutions PathCycleSemantics.problem (plainTarget edges))]
    [BEq (Solutions FixedCyclePaths.problem (fixedTarget edges))]
    [LawfulBEq (Solutions FixedCyclePaths.problem (fixedTarget edges))]
    (source : Enumeration (SourceSolutions edges))
    (plain : Enumeration (Solutions PathCycleSemantics.problem (plainTarget edges)))
    (fixed : Enumeration (Solutions FixedCyclePaths.problem (fixedTarget edges))) :
    source.values.length = plain.values.length ∧ source.values.length = fixed.values.length :=
  ⟨witness_count_eq (plainWitnesses edges) source plain,
    witness_count_eq (fixedWitnesses edges) source fixed⟩

open H07Complete SelectorSource SelectorSuffix SelectorRoster

private abbrev highOrder {k : Nat} (edges : List (Fin (k+1) × Fin (k+1))) :=
  TargetOrder (pairTable (chosenAnchor edges) edges).length k

private theorem high_enough {k : Nat} (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k) :
    2 ≤ highOrder edges := by
  unfold highOrder TargetOrder
  omega

def highTape {k : Nat} (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k) :
    List (Fin (highOrder edges+1) × Fin (highOrder edges+1)) :=
  SplitArcTape.tape (high_enough edges room) (emitFromSource (chosenAnchor edges) edges)

theorem high_target {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges) :
    plainTarget edges = ⟨highOrder edges+1,true,SplitArcTape.edgeAdj (highTape edges room)⟩ := by
  unfold plainTarget cycle
  rw [H07Selection.selected_target edges unique ordered room high]
  exact SplitArcTape.graph_from_tape (high_enough edges room) (emitFromSource (chosenAnchor edges) edges)

theorem high_size {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges) :
    ((plainTarget edges).n, (highTape edges room).length) =
      let s := SelectorSizes.size (k+1) edges.length (incidentCount (chosenAnchor edges) edges)
      (s.1+1, s.2) := by
  rw [high_target edges unique ordered room high, highTape, SplitArcTape.tape_length]
  exact congrArg (fun size : Nat × Nat => (size.1+1,size.2))
    (SelectorSizes.emitter_size (chosenAnchor edges) edges unique ordered)

theorem high_anchor_minimum {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges)
    (other : Fin (k+1)) :
    (plainTarget edges).n ≤ TargetOrder (pairTable other edges).length k + 1 ∧
      (highTape edges room).length ≤ (emitFromSource other edges).length := by
  have least : incidentCount (chosenAnchor edges) edges ≤ incidentCount other edges := by
    rcases H07Selection.chosen_key edges unique ordered other with low | tie
    · exact Nat.le_of_lt low
    · exact Nat.le_of_eq tie.1
  have comparison := SelectorSizes.least_degree_minimum (chosenAnchor edges) other edges unique ordered high least
  rw [high_target edges unique ordered room high, highTape, SplitArcTape.tape_length]
  exact ⟨Nat.add_le_add_right comparison.1 1, comparison.2⟩

end NPFormal.H07DirectedPaths
