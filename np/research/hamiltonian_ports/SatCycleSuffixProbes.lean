import SatCycleSuffixes
import SatPortRouteProbes
import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.SatCycleSuffixProbes
open Lean CSPRouteProbes ReductionRoute TypedGraphRoutes

abbrev Edges := List (Nat × Nat)

def inventoryCap : Nat := 24
def witnessCap : Nat := 40
def tspCap : Nat := 96

def splitEdges (n : Nat) (edges : Edges) : Edges :=
  if n<2 then [] else
    (List.range n).flatMap (fun j => [(3*j,3*j+1),(3*j+1,3*j+2)]) ++
      edges.map (fun (u,v) => (min (3*u+2) (3*v),max (3*u+2) (3*v)))

def directedPathEdges (n : Nat) (edges : Edges) : Edges :=
  if n<2 then [] else edges.map fun (u,v) => (u,if v=0 then n else v)

def undirectedPathEdges (n : Nat) (edges : Edges) : Edges :=
  if n<2 then [] else
    (0,3*n)::(splitEdges n edges).filter (· != (0,1))

def graphPacket (g : HamiltonianEncoding.Instance) (edges : Edges)
    (extra : List (String × Json) := []) : Json :=
  let actual := if g.n≤inventoryCap then
    let pairs := if g.directed then HamiltonianBounds.arcs g.adjacent else FiniteGraphCounts.edges g.adjacent
    toJson (pairs.map fun (u,v) => (u.val,v.val))
  else Json.null
  Json.mkObj ([("n",toJson g.n),("directed",toJson g.directed),("edges",toJson edges),("actual",actual)] ++ extra)

structure Destination (Q : Problem) where
  order : Q.Instance → Nat
  packet : Q.Instance → Nat → Edges → Json
  word : (q : Q.Instance) → Solutions Q q → List Nat
  cap : Nat := 0

def split : Destination (cycleProblem false) where
  order g := g.val.n
  packet g n edges := graphPacket g.val (splitEdges n edges)
  word _ w := Testing.GraphCases.codeOrder w.val.val

def directedPath : Destination PathCycleSemantics.problem where
  order g := g.n
  packet g n edges := graphPacket g (directedPathEdges n edges)
  word _ w := Testing.GraphCases.codeOrder w.val.val

def fixedPath : Destination FixedCyclePaths.problem where
  order g := g.graph.n
  packet g n edges := graphPacket g.graph (directedPathEdges n edges)
    [("start",toJson g.start.val),("end",toJson g.finish.val)]
  word _ w := Testing.GraphCases.codeOrder w.val.val

def undirectedPath : Destination SatCycleSuffixes.undirectedPathProblem where
  order g := g.val.n
  packet g n edges := graphPacket g.val (undirectedPathEdges n edges)
  word _ w := Testing.GraphCases.codeOrder w.val.val

def longestPath : Destination RegisteredLongestPath.problem where
  order g := g.n
  packet g n edges := graphPacket ⟨g.n,false,g.adjacent⟩ (undirectedPathEdges n edges)
    [("threshold",toJson g.minimum)]
  word _ w := (List.finRange w.val.1).map (fun i => (w.val.2 i).val)

def longestCycle : Destination SpanningLongestCycle.problem where
  order g := g.n
  packet g _ edges := graphPacket ⟨g.n,false,g.adjacent⟩ edges [("threshold",toJson g.minimum)]
  word _ w := (List.finRange w.val.1).map (fun i => (w.val.2 i).val)

def tsp : Destination WeightedTours.problem where
  order g := g.n
  packet g _ edges :=
    let labels := List.finRange g.n
    let weights := if g.n≤inventoryCap then toJson (labels.map fun u => labels.map (g.weight u)) else Json.null
    Json.mkObj [("n",toJson g.n),("bits",toJson g.weightBits),("budget",toJson g.budget),
      ("budget_bits",toJson g.budgetBits),("pairs",toJson (WeightedTours.pairs g)),
      ("payload",toJson (WeightedTours.payload g)),("support_edges",toJson edges),("weights",weights)]
  word _ w := Testing.GraphCases.codeOrder w.val.val
  cap := tspCap

def probes {P A Q : Problem} (id : String) (directed : Bool) (route : Route P Q)
    (factorOne : ∀ p,(factorTrace route p).prod=1) (prefixRoute : Route P A) (asCNF : A.Instance → CNF)
    (source : View P) (target : Destination Q) : IO Unit := do
  for p in source.samples do
    let cnf := asCNF (evaluate prefixRoute p)
    let g := (SatPorts.output directed true cnf).val
    let q := evaluate route p
    let n := target.order q
    let e := exactWitnesses route p (factorOne p)
    let overCap := target.cap != 0 && n>target.cap
    let witnesses := if n≤witnessCap then (source.models p).map (fun w =>
      let output := e.encode w
      Json.arr #[source.word p w,toJson (target.word q output),source.word p (e.decode output)]) else []
    let edges := if overCap then [] else SatPortProbes.graphEdges directed true cnf
    let output := target.packet q g.n edges
    IO.println (Json.mkObj [("route",toJson id),("source",source.data p),("cnf",NumericRouteProbes.dataCNF cnf),
      ("cycle_order",toJson g.n),("target_order",toJson n),("target",output),
      ("factors",toJson (factorTrace route p)),("witnesses",toJson witnesses)]).compress

end NPFormal.SatCycleSuffixProbes
