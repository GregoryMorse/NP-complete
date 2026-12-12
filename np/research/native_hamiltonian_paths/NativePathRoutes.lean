import NativePathPrefix
import RegisteredLongestPath
import FixedCyclePaths
import OneLeafEdgeCounts
import SplitCycleDestinations

set_option autoImplicit false

namespace NPFormal.NativePathRoutes

open NativePathPrefix

def directedLongest (g : DirectedSplit.Instance) : RegisteredLongestPath.Instance :=
  RegisteredLongestPath.target (DirectedUndirectedPaths.target g)

theorem split_undirected (g : DirectedSplit.Instance) :
    (DirectedUndirectedPaths.target g).directed = false := by
  unfold DirectedUndirectedPaths.target
  split <;> rfl

def directedLongestWitnesses (g : DirectedSplit.Instance) :
    WitnessEquiv (Solutions DirectedSplit.problem g)
      (Solutions RegisteredLongestPath.problem (directedLongest g)) :=
  (DirectedUndirectedPaths.reduction.witnesses g).trans
    (RegisteredLongestPath.witnesses (DirectedUndirectedPaths.target g) (split_undirected g))

def undirectedPath (compact : Bool) (g : Input) : HamiltonianEncoding.Instance :=
  DirectedUndirectedPaths.target (directed compact g)

def fixedPath (compact : Bool) (g : Input) : FixedCyclePaths.Instance :=
  FixedCyclePaths.target (directed compact g)

def longestPath (compact : Bool) (g : Input) : RegisteredLongestPath.Instance :=
  directedLongest (directed compact g)

def tsp (compact : Bool) (g : Input) (orientation : g.graph.directed = false) : WeightedTours.Instance :=
  HamiltonianCosts.output true (undirected compact g orientation)

def longestCycle (compact : Bool) (g : Input) : SpanningLongestPath.Instance :=
  SpanningLongestCycle.target (cycle compact g)

def undirectedPathWitnesses (compact : Bool) (g : Input) (orientation : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions PathCycleSemantics.problem (undirectedPath compact g)) :=
  (directedWitnesses compact g orientation).trans
    (DirectedUndirectedPaths.reduction.witnesses (directed compact g))

def fixedPathWitnesses (compact : Bool) (g : Input) (orientation : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions FixedCyclePaths.problem (fixedPath compact g)) :=
  (directedWitnesses compact g orientation).trans (FixedCyclePaths.witnesses (directed compact g))

def longestPathWitnesses (compact : Bool) (g : Input) (orientation : g.graph.directed = true) :
    WitnessEquiv (Source g) (Solutions RegisteredLongestPath.problem (longestPath compact g)) :=
  (directedWitnesses compact g orientation).trans (directedLongestWitnesses (directed compact g))

def tspWitnesses (compact : Bool) (g : Input) (orientation : g.graph.directed = false) :
    WitnessEquiv (Source g) (Solutions WeightedTours.problem (tsp compact g orientation)) :=
  (undirectedWitnesses compact g orientation).trans
    ((HamiltonianCosts.reduction true).witnesses (undirected compact g orientation))

def longestCycleWitnesses (compact : Bool) (g : Input) (orientation : g.graph.directed = false) :
    WitnessEquiv (Source g) (Solutions SpanningLongestCycle.problem (longestCycle compact g)) :=
  (NativePathPrefix.witnesses compact g).trans
    (SpanningLongestCycle.witnesses (cycle compact g)
      ((NativePathPrefix.orientation compact g).trans orientation))

end NPFormal.NativePathRoutes
