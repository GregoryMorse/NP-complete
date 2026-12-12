import SatMixedRoutes
import NPFormal.Testing.NumericRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.SatMixedProbes
open Lean
open SatMixedRoutes
open NumericILP (sumProblem knapsackProblem)

def codes {n : Nat} (accepts : (Fin n → Bool) → Bool) : List {w // accepts w=true} :=
  (List.finRange (2^n)).filterMap fun u =>
    let b := (BitCodes.equivalence n).decode u
    if h : accepts b=true then some ⟨b,h⟩ else none

def originals (p : CNF) : List (Solutions satProblem p) :=
  if p.n≤6 then (codes (SatSubsetSum.satTruth p)).map (NumericRouteProbes.cnfModels p).decode else []

def report {Q : Problem} (p : CNF) (route : ParsimoniousReduction satProblem Q)
    (view : NumericRouteProbes.View Q) : Json :=
  let out := route.map p
  let e := (route.witnesses p).trans (view.models out)
  let original := originals p
  let encodings := original.map fun a =>
    let v := e.encode a
    [BitCodes.encode _ a.val,BitCodes.encode _ v.val,BitCodes.encode _ (e.decode v).val]
  let decodings := if view.width out≤9 then (codes (view.accepts out)).map fun v =>
    let a := e.decode v
    [BitCodes.encode _ v.val,BitCodes.encode _ a.val,BitCodes.encode _ (e.encode a).val]
    else []
  Json.mkObj [("target",view.data out),("forward",toJson encodings),("backward",toJson decodings)]

def rawReport (p : CNF) (r : SatMixedRoutes.Recipe) : Json :=
  let route := rawRoute r
  let out := route.map p
  let e := route.witnesses p
  let encodings := (originals p).flatMap fun a => (List.finRange (route.factor p)).map fun tag =>
    let b := e.decode (a,tag)
    let (a',tag') := e.encode b
    [BitCodes.encode _ a.val,tag.val,BitCodes.encode _ b.val,BitCodes.encode _ a'.val,tag'.val]
  let decodings := if out.n≤9 then (codes (PartitionCore.raw out.items)).map fun b =>
    let (a,tag) := e.encode b
    [BitCodes.encode _ b.val,BitCodes.encode _ a.val,tag.val,BitCodes.encode _ (e.decode (a,tag)).val]
    else []
  Json.mkObj [("factor",toJson (route.factor p)),("target",NumericRouteProbes.partition.data out),
    ("forward",toJson encodings),("backward",toJson decodings)]

def name : SatMixedRoutes.Recipe → String
  | .uniform => "uniform"
  | .mixed => "mixed"

def reports {Q : Problem} (p : CNF) (metrics : List (Q.Instance → Nat))
    (route : SatMixedRoutes.Recipe → ParsimoniousReduction satProblem Q)
    (view : NumericRouteProbes.View Q) : Json :=
  Json.mkObj [("candidates",toJson (recipes.map (fun r => report p (route r) view))),
    ("frontier",toJson ((frontier metrics route p).map name))]

def profile (p : CNF) (tails : Bool) : IO Unit := do
  let base := [("source",NumericRouteProbes.dataCNF p),
    ("subset-sum",reports p sumMetrics subsetSum NumericRouteProbes.sum)]
  let extra := if tails then [
      ("knapsack",reports p sackMetrics toKnapsack NumericRouteProbes.knapsack),
      ("partition",reports p partMetrics toPartition NumericRouteProbes.partition),
      ("oriented-partition",toJson (recipes.map (rawReport p)))]
    else []
  IO.println (Json.mkObj (base++extra)).compress

end NPFormal.SatMixedProbes
