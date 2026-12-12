import RankedSubsetOrder
import RankedNumericProbes
import SparseThresholdCounts
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.FifteenSubsetProbes
open Lean RankedNumericProbes

def graphData (p : SubsetDuality.Instance) : Json := Json.mkObj [
  ("n",toJson p.graph.n),("threshold",toJson p.bound),
  ("edges",toJson ((ThreeColorExtension.edges p.graph).map (fun (u,v) => [u.val,v.val])))]

def view (kind : SubsetDuality.Kind) : NumericRouteProbes.View (SubsetDuality.problem kind) where
  width p := p.graph.n
  accepts := SubsetCountBounds.truth kind
  models p := (WitnessEquiv.refl _).restrict (SubsetDuality.valid kind p)
    (fun w => SubsetCountBounds.truth kind p w=true) (fun w => (SubsetCountBounds.truth_iff kind p w).symm)
  data := graphData
  samples := []

def probe (b : Nat) (full : Bool) : IO Unit := do
  let words := FifteenChoiceProbes.sampleWords (P:=ordinals) b (RankedFifteenBounds.amount b) (rank b) full
  let data (kind : SubsetDuality.Kind) :=
    let order := FifteenChoiceProbes.pairs (P:=ordinals) b (view kind)
      (RankedSubsetOrder.exact kind id rank) (RankedSubsetOrder.strict kind id rank)
      (RankedFifteenSubset.decision kind id rank) words (fun w => toJson w.val.val)
    let inactive := FifteenChoiceProbes.pairs (P:=ordinals) b (view kind)
      (RankedFifteenSubset.exact kind id rank) (RankedFifteenSubset.strict kind id rank)
      (RankedFifteenSubset.decision kind id rank) words (fun w => toJson w.val.val)
    Json.mkObj [("order",order),("inactive",inactive)]
  IO.println (Json.mkObj [("exponent",toJson b),("independent-set",data .independent),
    ("vertex-cover",data .cover),("clique",data .clique)]).compress

def sparse (n : Nat) (edges : List (Nat × Nat)) : IO Unit := do
  let base := FifteenChoiceProbes.subsetInput n edges 0
  let thresholds := (List.range (n+3)).map (fun i : Nat => (i : Int)-1)
  let data (kind : SubsetDuality.Kind) :=
    thresholds.map (fun k => SubsetCountBounds.models kind
      (SubsetDuality.output .independent kind {base with bound := k}))
  let spectra := thresholds.map (fun k => SparseThresholdCounts.spectra n k.toNat edges.length)
  IO.println (Json.mkObj [("n",toJson n),("edges",toJson (edges.map (fun (u,v) => [u,v]))),
    ("independent-set",toJson (data .independent)),("vertex-cover",toJson (data .cover)),
    ("clique",toJson (data .clique)),("spectra",toJson spectra)]).compress

end NPFormal.FifteenSubsetProbes
