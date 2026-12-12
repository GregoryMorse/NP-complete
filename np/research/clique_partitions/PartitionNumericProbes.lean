import PartitionNumericCube
import PartitionProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.PartitionNumericProbes
open Lean
open CliquePartitionWords (Instance problem)
open PartitionNumericFrontier
open NumericILP (sumProblem knapsackProblem SumInstance KnapsackInstance)

def label : Recipe → String
  | .direct => "direct"
  | .compact => "compact"
  | .binary => "binary"
  | .compactThree => "compactThree"
  | .binaryThree => "binaryThree"
  | .directChain => "directChain"
  | .compactChain => "compactChain"
  | .binaryChain => "binaryChain"

def numbers {n : Nat} (v : Fin n → Nat) : Json := toJson (List.ofFn v)
def bits {n : Nat} (v : Fin n → Bool) : Json := toJson (List.ofFn v)

def sumFields (p : SumInstance) : List Json := [numbers p.items,toJson p.target]
def sackFields (p : KnapsackInstance) : List Json :=
  [numbers p.weights,numbers p.profits,toJson p.capacity,toJson p.goal]
def partFields (p : PartitionSum.Instance) : List Json := [numbers p.items]

def row {Q : Problem} (p : Instance) (originals : List (Solutions problem p))
    (metrics : List (Q.Instance → Nat)) (fields : Q.Instance → List Json)
    (mask : (q : Q.Instance) → Solutions Q q → Json)
    (route : Recipe → ParsimoniousReduction problem Q) (r : Recipe) : Json :=
  let view := PartitionProbes.partitionView
  let out := (route r).map p
  let codec := (route r).witnesses p
  let pairs := originals.map fun w =>
    let b := codec.encode w
    Json.arr #[view.word p w,mask out b,view.word p (codec.decode b)]
  Json.mkObj [("recipe",toJson (label r)),("instance",toJson (fields out)),
    ("size",toJson (metrics.map (· out))),("words",toJson pairs)]

def report {Q : Problem} (p : Instance) (originals : List (Solutions problem p))
    (metrics : List (Q.Instance → Nat)) (fields : Q.Instance → List Json)
    (mask : (q : Q.Instance) → Solutions Q q → Json)
    (route : Recipe → ParsimoniousReduction problem Q) : Json :=
  Json.mkObj [("recipes",toJson (recipes.map (row p originals metrics fields mask route))),
    ("frontier",toJson ((frontier metrics route p).map label))]

def rawReport (p : Instance) (originals : List (Solutions problem p)) (r : Recipe) : Json :=
  let view := PartitionProbes.partitionView
  let route := rawPartition r
  let codec := route.witnesses p
  let pairs := originals.flatMap fun w => (List.finRange (route.factor p)).map fun tag =>
    let out := codec.decode (w,tag)
    let back := codec.encode out
    Json.arr #[view.word p w,toJson tag.val,bits out.val,view.word p back.1,toJson back.2.val]
  Json.mkObj [("recipe",toJson (label r)),("factor",toJson (route.factor p)),("words",toJson pairs)]

def portfolio (p : Instance) (destination witnessLimit : Nat) : IO Unit := do
  let view := PartitionProbes.partitionView
  let originals := if witnessLimit=0 then [] else (view.models p).take witnessLimit
  let result := match destination with
    | 0 => report (Q:=sumProblem) p originals sumMetrics sumFields (fun _ w => bits w.val) subsetSum
    | 1 => report (Q:=knapsackProblem) p originals sackMetrics sackFields (fun _ w => bits w.val) knapsack
    | _ => report (Q:=PartitionSum.problem) p originals partMetrics partFields (fun _ w => bits w.val) partition
  let raw := if destination=2 then recipes.map (rawReport p originals) else []
  IO.println (Json.mkObj [("source",view.data p),("target",result),("raw",toJson raw)]).compress

def cube (p : Instance) (sign : 0≤p.bound) (two : PartitionBinaryCNF.cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) : IO Unit := do
  let view := PartitionProbes.partitionView
  let orig := view.models p
  let exact := PartitionNumericCube.exact sign two complete
  let strict := PartitionNumericCube.factorTwo sign two complete
  let exactPairs := orig.map fun w =>
    let a := exact.encode w
    Json.arr #[view.word p w,bits a.val,view.word p (exact.decode a)]
  let divided := orig.flatMap fun w => (List.finRange 2).map fun tag =>
    let a := strict.encode (w,tag)
    let (back,i) := strict.decode a
    Json.arr #[view.word p w,toJson tag.val,bits a.val,view.word p back,toJson i.val]
  let sizes := [0,p.graph.n-1,p.graph.n-1+1].map fun n =>
    let s := PartitionNumericCube.zeroSum n
    let k := NumericILP.sumToKnapsack s
    [sumMetrics.map (· s),sackMetrics.map (· k)]
  IO.println (Json.mkObj [("source",view.data p),("sizes",toJson sizes),
    ("exact",toJson exactPairs),("division",toJson divided)]).compress

end NPFormal.PartitionNumericProbes
