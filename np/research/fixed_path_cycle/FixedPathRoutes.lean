import FixedPathCycle
import DirectedUndirectedPaths
import SplitCycleDestinations

set_option autoImplicit false

namespace NPFormal.FixedPathRoutes

abbrev Source (g : FixedCyclePaths.Instance) := Solutions FixedCyclePaths.problem g

def undirectedCycle (dropDirect : Bool) (g : FixedCyclePaths.Instance) : HamiltonianEncoding.Instance :=
  DirectedSplit.targetGraph (FixedPathCycle.target dropDirect g)

def tsp (dropDirect : Bool) (g : FixedCyclePaths.Instance) : WeightedTours.Instance :=
  SplitCycleDestinations.tspTarget true (FixedPathCycle.target dropDirect g)

def directedPath (dropDirect : Bool) (g : FixedCyclePaths.Instance) : HamiltonianEncoding.Instance :=
  DirectedCyclePaths.graph (FixedPathCycle.target dropDirect g)

def undirectedPath (dropDirect : Bool) (g : FixedCyclePaths.Instance) : HamiltonianEncoding.Instance :=
  DirectedUndirectedPaths.target (FixedPathCycle.target dropDirect g)

def longestPath (dropDirect : Bool) (g : FixedCyclePaths.Instance) : SpanningLongestPath.Instance :=
  SpanningLongestPath.target (undirectedPath dropDirect g)

def longestCycle (dropDirect : Bool) (g : FixedCyclePaths.Instance) : SpanningLongestPath.Instance :=
  SplitCycleDestinations.longestTarget (FixedPathCycle.target dropDirect g)

theorem undirected (dropDirect : Bool) (g : FixedCyclePaths.Instance) :
    (undirectedPath dropDirect g).directed = false := by
  unfold undirectedPath DirectedUndirectedPaths.target
  split <;> rfl

theorem positive_order (dropDirect : Bool) (g : FixedCyclePaths.Instance) :
    0 < (undirectedPath dropDirect g).n := by
  unfold undirectedPath DirectedUndirectedPaths.target
  split
  · show 0 < (FixedPathCycle.target dropDirect g).n*3+1
    omega
  · decide

def cycleWitnesses (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions HamiltonianEncoding.problem (undirectedCycle dropDirect g)) :=
  (FixedPathCycle.witnesses dropDirect g directed).trans
    (DirectedSplit.reduction.witnesses (FixedPathCycle.target dropDirect g))

def tspWitnesses (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions WeightedTours.problem (tsp dropDirect g)) :=
  (FixedPathCycle.witnesses dropDirect g directed).trans
    (SplitCycleDestinations.tspWitnesses true (FixedPathCycle.target dropDirect g))

def directedPathWitnesses (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions PathCycleSemantics.problem (directedPath dropDirect g)) :=
  (FixedPathCycle.witnesses dropDirect g directed).trans
    (DirectedCyclePaths.pathWitnesses (FixedPathCycle.target dropDirect g))

def undirectedPathWitnesses (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions PathCycleSemantics.problem (undirectedPath dropDirect g)) :=
  (FixedPathCycle.witnesses dropDirect g directed).trans
    (DirectedUndirectedPaths.reduction.witnesses (FixedPathCycle.target dropDirect g))

def longestPathWitnesses (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions SpanningLongestPath.problem (longestPath dropDirect g)) :=
  (undirectedPathWitnesses dropDirect g directed).trans
    (SpanningLongestPath.witnesses (undirectedPath dropDirect g) (undirected dropDirect g))

def longestCycleWitnesses (dropDirect : Bool) (g : FixedCyclePaths.Instance) (directed : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions SpanningLongestCycle.problem (longestCycle dropDirect g)) :=
  (FixedPathCycle.witnesses dropDirect g directed).trans
    (SplitCycleDestinations.longestWitnesses (FixedPathCycle.target dropDirect g))

end NPFormal.FixedPathRoutes
