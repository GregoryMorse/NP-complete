import NativePathRoutes
import SplitArcCardinality

set_option autoImplicit false

namespace NPFormal.NativePathRouteSizes

open NativePathRoutes NativePathPrefix PathCycleSemantics

theorem directed_prefix (compact : Bool) (g : Input) (orientation : g.graph.directed = true) :
    (directed compact g).n = (if 0 < g.graph.n then g.graph.n+1 else 2) ∧
    (HamiltonianBounds.arcs (directed compact g).adjacent).length =
      if 0 < g.graph.n then
        if compact then (HamiltonianBounds.arcs g.graph.adjacent).length +
          maskSize (selectedMasks g.graph).1 + maskSize (selectedMasks g.graph).2
        else (HamiltonianBounds.arcs g.graph.adjacent).length + 2*g.graph.n
      else 2 := by
  have size := order compact g
  have live : 2 ≤ g.graph.n+1 ↔ 0 < g.graph.n := by omega
  refine ⟨?_,?_⟩
  · simpa only [directed,minimumOrder,orientation,ite_true,live] using size
  · cases compact
    · exact (parameters g.graph g.symmetric).2.2.1 orientation
    · exact (selected_parameters g).2.2.1 orientation

theorem undirected_path (compact : Bool) (g : Input) (orientation : g.graph.directed = true) :
    let N := (directed compact g).n
    let M := (HamiltonianBounds.arcs (directed compact g).adjacent).length
    (undirectedPath compact g).n = 3*N+1 ∧
      (FiniteGraphCounts.edges (undirectedPath compact g).adjacent).length = 2*N+M :=
  ⟨DirectedUndirectedPaths.vertices (directed compact g) (directed_live compact g orientation),
    OneLeafEdgeCounts.target_edges (directed compact g) (directed_live compact g orientation)⟩

theorem longest_path_from_cycle (g : DirectedSplit.Instance) :
    let N := if 2 ≤ g.n then 3*g.n+1 else 2
    let M := if 2 ≤ g.n then 2*g.n+(HamiltonianBounds.arcs g.adjacent).length else 0
    (directedLongest g).n = N ∧ (directedLongest g).minimum = N ∧
      (FiniteGraphCounts.edges (directedLongest g).adjacent).length = M := by
  dsimp only
  have before := RegisteredLongestPath.parameters (DirectedUndirectedPaths.target g)
  change _ ∧ _ ∧ _ at before
  by_cases live : 2 ≤ g.n
  · have size := DirectedUndirectedPaths.vertices g live
    have edges := OneLeafEdgeCounts.target_edges g live
    have nonempty : 1 ≤ 3*g.n+1 := by omega
    simpa only [directedLongest,ite_eq_left live,size,edges,Nat.max_eq_right nonempty] using before
  · have small := OneLeafEdgeCounts.small_size g live
    have size : (DirectedUndirectedPaths.target g).n = 2 := congrArg Prod.fst small
    have edges : (FiniteGraphCounts.edges (DirectedUndirectedPaths.target g).adjacent).length = 0 :=
      congrArg Prod.snd small
    simpa only [directedLongest,ite_eq_right live,size,edges,show max 1 2 = 2 by decide] using before

theorem longest_path (compact : Bool) (g : Input) (orientation : g.graph.directed = true) :
    let N := (directed compact g).n
    let M := (HamiltonianBounds.arcs (directed compact g).adjacent).length
    (longestPath compact g).n = 3*N+1 ∧ (longestPath compact g).minimum = 3*N+1 ∧
      (FiniteGraphCounts.edges (longestPath compact g).adjacent).length = 2*N+M := by
  simpa only [longestPath,ite_eq_left (directed_live compact g orientation)] using
    longest_path_from_cycle (directed compact g)

theorem fixed_path_positions (compact : Bool) (g : Input) (orientation : g.graph.directed = true) :
    (fixedPath compact g).graph.n = (directed compact g).n+1 ∧
    (fixedPath compact g).start.val = 0 ∧ (fixedPath compact g).finish.val = (directed compact g).n := by
  have order := DirectedCyclePaths.graph_order (directed compact g)
  rw [DirectedCyclePaths.outputOrder,ite_eq_left (directed_live compact g orientation)] at order
  refine ⟨order,rfl,?_⟩
  change (DirectedCyclePaths.graph (directed compact g)).n - 1 = (directed compact g).n
  rw [order]
  omega

theorem undirected_prefix (compact : Bool) (g : Input) (orientation : g.graph.directed = false) :
    let t := cycle compact g
    t.n = (if 2 ≤ g.graph.n then g.graph.n+1 else 3) ∧
    (FiniteGraphCounts.edges t.adjacent).length =
      if 2 ≤ g.graph.n then
        (FiniteGraphCounts.edges g.graph.adjacent).length +
          (if compact then maskSize (selectedMasks g.graph).1 else g.graph.n)
      else 3 := by
  have size := order compact g
  have live : 3 ≤ g.graph.n+1 ↔ 2 ≤ g.graph.n := by omega
  refine ⟨?_,?_⟩
  · simpa only [minimumOrder,orientation,Bool.false_eq_true,ite_false,live] using size
  · cases compact
    · exact (parameters g.graph g.symmetric).2.2.2 orientation
    · exact (selected_parameters g).2.2.2 orientation

theorem longest_cycle (compact : Bool) (g : Input) (orientation : g.graph.directed = false) :
    let N := if 2 ≤ g.graph.n then g.graph.n+1 else 3
    let M := if 2 ≤ g.graph.n then (FiniteGraphCounts.edges g.graph.adjacent).length +
        (if compact then maskSize (selectedMasks g.graph).1 else g.graph.n) else 3
    (longestCycle compact g).n = N ∧ (longestCycle compact g).minimum = N ∧
      (FiniteGraphCounts.edges (longestCycle compact g).adjacent).length = M := by
  have details := undirected_prefix compact g orientation
  exact ⟨details.1,details.1,details.2⟩

theorem tsp_parameters (compact : Bool) (g : Input) (orientation : g.graph.directed = false) :
    let N := if 2 ≤ g.graph.n then g.graph.n+1 else 3
    let w := tsp compact g orientation
    w.n = N ∧ WeightedTours.pairs w = N*(N-1)/2 ∧ w.weightBits = 1 ∧
      w.budget = 0 ∧ w.budgetBits = 1 ∧ WeightedTours.payload w = N*(N-1)/2+1 := by
  have order : (undirected compact g orientation).n = (if 2 ≤ g.graph.n then g.graph.n+1 else 3) :=
    (undirected_prefix compact g orientation).1
  have sizes := HamiltonianCosts.zero_one_parameters (undirected compact g orientation)
  have pairs : WeightedTours.pairs (tsp compact g orientation) =
      (undirected compact g orientation).n*((undirected compact g orientation).n-1)/2 := rfl
  dsimp only
  simpa only [order,tsp] using
    (show (tsp compact g orientation).n = (undirected compact g orientation).n ∧
      WeightedTours.pairs (tsp compact g orientation) =
        (undirected compact g orientation).n*((undirected compact g orientation).n-1)/2 ∧ _ from
      ⟨sizes.1,pairs,sizes.2⟩)

theorem tsp_format_minimum (compact : Bool) (g : Input) (orientation : g.graph.directed = false)
    (alt : WeightedTours.Instance)
    (retain : Fin (undirected compact g orientation).n → Fin alt.n) (injective : Function.Injective retain) :
    (tsp compact g orientation).n ≤ alt.n ∧ WeightedTours.pairs (tsp compact g orientation) ≤ WeightedTours.pairs alt ∧
      (tsp compact g orientation).weightBits ≤ alt.weightBits ∧ (tsp compact g orientation).budgetBits ≤ alt.budgetBits ∧
      WeightedTours.payload (tsp compact g orientation) ≤ WeightedTours.payload alt :=
  HamiltonianCosts.unsigned_format_optimum (undirected compact g orientation) alt retain (fun _ _ same => injective same)

theorem fixed_path_arcs (compact : Bool) (g : Input) (orientation : g.graph.directed = true)
    (loopless : ∀ u, (directed compact g).adjacent u u = false) :
    (HamiltonianBounds.arcs (fixedPath compact g).graph.adjacent).length =
      (HamiltonianBounds.arcs (directed compact g).adjacent).length :=
  SplitArcCardinality.preserved (directed compact g) (directed_live compact g orientation) loopless

theorem prefix_dominance (g : Input) :
    (cycle true g).n = (cycle false g).n ∧
      (g.graph.directed = true → (HamiltonianBounds.arcs (cycle true g).adjacent).length ≤
        (HamiltonianBounds.arcs (cycle false g).adjacent).length) ∧
      (g.graph.directed = false → (FiniteGraphCounts.edges (cycle true g).adjacent).length ≤
        (FiniteGraphCounts.edges (cycle false g).adjacent).length) :=
  selected_size_dominance g

theorem directed_outputs_dominance (g : Input) (orientation : g.graph.directed = true) :
    (undirectedPath true g).n = (undirectedPath false g).n ∧
    (FiniteGraphCounts.edges (undirectedPath true g).adjacent).length ≤
      (FiniteGraphCounts.edges (undirectedPath false g).adjacent).length ∧
    (longestPath true g).minimum = (longestPath false g).minimum := by
  have n : (directed true g).n = (directed false g).n := (prefix_dominance g).1
  have m := (prefix_dominance g).2.1 orientation
  change (HamiltonianBounds.arcs (directed true g).adjacent).length ≤
    (HamiltonianBounds.arcs (directed false g).adjacent).length at m
  have upTrue := undirected_path true g orientation
  have upFalse := undirected_path false g orientation
  have lpTrue := longest_path true g orientation
  have lpFalse := longest_path false g orientation
  refine ⟨by rw [upTrue.1,upFalse.1,n],?_,by rw [lpTrue.2.1,lpFalse.2.1,n]⟩
  rw [upTrue.2,upFalse.2]
  omega

theorem undirected_outputs_dominance (g : Input) (orientation : g.graph.directed = false) :
    WeightedTours.payload (tsp true g orientation) = WeightedTours.payload (tsp false g orientation) ∧
    (FiniteGraphCounts.edges (longestCycle true g).adjacent).length ≤
      (FiniteGraphCounts.edges (longestCycle false g).adjacent).length :=
  ⟨(tsp_parameters true g orientation).2.2.2.2.2.trans
      (tsp_parameters false g orientation).2.2.2.2.2.symm,
    (prefix_dominance g).2.2 orientation⟩

end NPFormal.NativePathRouteSizes
