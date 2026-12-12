import DirectedUndirectedPaths
import H07DirectedPaths
import SpanningLongestPath
import OneLeafEdgeCounts

namespace NPFormal.H07UndirectedPaths

open H07DirectedPaths (cycle cycleWitnesses SourceSolutions)

def pathTarget {n : Nat} (edges : List (Fin n × Fin n)) : HamiltonianEncoding.Instance :=
  DirectedUndirectedPaths.target (cycle edges)

def longestTarget {n : Nat} (edges : List (Fin n × Fin n)) : SpanningLongestPath.Instance :=
  SpanningLongestPath.target (pathTarget edges)

theorem undirected {n : Nat} (edges : List (Fin n × Fin n)) : (pathTarget edges).directed = false := by
  unfold pathTarget DirectedUndirectedPaths.target
  split <;> rfl

theorem nonempty {n : Nat} (edges : List (Fin n × Fin n)) : 0 < (pathTarget edges).n := by
  unfold pathTarget DirectedUndirectedPaths.target
  split
  · show 0 < (cycle edges).n*3+1
    omega
  · decide

noncomputable def pathWitnesses {n : Nat} (edges : List (Fin n × Fin n)) :
    WitnessEquiv (SourceSolutions edges) (Solutions PathCycleSemantics.problem (pathTarget edges)) :=
  (cycleWitnesses edges).trans (DirectedUndirectedPaths.reduction.witnesses (cycle edges))

noncomputable def longestWitnesses {n : Nat} (edges : List (Fin n × Fin n)) :
    WitnessEquiv (SourceSolutions edges) (Solutions SpanningLongestPath.problem (longestTarget edges)) :=
  (pathWitnesses edges).trans (SpanningLongestPath.witnesses (pathTarget edges) (undirected edges))

theorem exact_count {n : Nat} (edges : List (Fin n × Fin n))
    [BEq (Solutions PathCycleSemantics.problem (pathTarget edges))]
    [LawfulBEq (Solutions PathCycleSemantics.problem (pathTarget edges))]
    [BEq (Solutions SpanningLongestPath.problem (longestTarget edges))]
    [LawfulBEq (Solutions SpanningLongestPath.problem (longestTarget edges))]
    (source : Enumeration (SourceSolutions edges))
    (path : Enumeration (Solutions PathCycleSemantics.problem (pathTarget edges)))
    (longest : Enumeration (Solutions SpanningLongestPath.problem (longestTarget edges))) :
    source.values.length = path.values.length ∧ source.values.length = longest.values.length :=
  ⟨witness_count_eq (pathWitnesses edges) source path,
    witness_count_eq (longestWitnesses edges) source longest⟩

open H07Complete SelectorSource SelectorSuffix SelectorRoster

private def arcSize (g : DirectedSplit.Instance) : Nat × Nat :=
  (g.n, (HamiltonianBounds.arcs g.adjacent).length)

private def pathSize (g : HamiltonianEncoding.Instance) : Nat × Nat :=
  (g.n, (FiniteGraphCounts.edges g.adjacent).length)

private def grow (size : Nat × Nat) : Nat × Nat :=
  (3*size.1+1, 2*size.1+size.2)

private theorem suffix_size (g : DirectedSplit.Instance) (live : 2 ≤ g.n) :
    pathSize (DirectedUndirectedPaths.target g) = grow (arcSize g) :=
  Prod.ext (DirectedUndirectedPaths.vertices g live) (OneLeafEdgeCounts.target_edges g live)

private theorem selected_live {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges) :
    2 ≤ (cycle edges).n := by
  have size := congrArg Prod.fst (H07Selection.selected_sizes edges unique ordered room high)
  change (cycle edges).n = k+1+11*SelectorSizes.pairCount (incidentCount (chosenAnchor edges) edges) at size
  omega

theorem high_size {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges) :
    let d := incidentCount (chosenAnchor edges) edges
    let p := SelectorSizes.pairCount d
    pathSize (pathTarget edges) = (3*(k+1)+33*p+1, 2*(k+1)+2*(edges.length-d)+46*p) := by
  dsimp only
  unfold pathTarget
  rw [suffix_size _ (selected_live edges unique ordered room high)]
  have size : arcSize (cycle edges) =
      SelectorSizes.size (k+1) edges.length (incidentCount (chosenAnchor edges) edges) :=
    H07Selection.selected_sizes edges unique ordered room high
  rw [size]
  apply Prod.ext
  · simp only [grow,SelectorSizes.size]
    omega
  · simp only [grow,SelectorSizes.size]
    omega

theorem high_anchor_minimum {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges)
    (other : Fin (k+1)) :
    let out := DirectedUndirectedPaths.target (H07DirectedPaths.directedView (H07Complete.selectorTarget edges other))
    (pathSize (pathTarget edges)).1 ≤ (pathSize out).1 ∧
      (pathSize (pathTarget edges)).2 ≤ (pathSize out).2 := by
  dsimp only
  let alt := H07DirectedPaths.directedView (H07Complete.selectorTarget edges other)
  have liveAlt : 2 ≤ alt.n := by
    change 2 ≤ TargetOrder (pairTable other edges).length k
    unfold TargetOrder
    omega
  change (pathSize (DirectedUndirectedPaths.target (cycle edges))).1 ≤
      (pathSize (DirectedUndirectedPaths.target alt)).1 ∧
    (pathSize (DirectedUndirectedPaths.target (cycle edges))).2 ≤
      (pathSize (DirectedUndirectedPaths.target alt)).2
  rw [suffix_size _ (selected_live edges unique ordered room high),suffix_size _ liveAlt]
  have comparisons : (cycle edges).n ≤ alt.n ∧ (arcSize (cycle edges)).2 ≤ (arcSize alt).2 :=
    H07Selection.selected_minimum edges unique ordered room high other
  have vertexOrder : (arcSize (cycle edges)).1 ≤ (arcSize alt).1 := comparisons.1
  simp only [grow]
  exact ⟨by omega,by have := comparisons.2; omega⟩

end NPFormal.H07UndirectedPaths
