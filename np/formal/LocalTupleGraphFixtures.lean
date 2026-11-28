import NPFormal.GraphSubset.SatIndependentSet
import NPFormal.Testing.SubsetCases
import NPFormal.Testing.WeightedRowCases
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.Testing.SubsetCases

private abbrev Raw := Nat × List (List (Nat × Bool))

private def parse (raw : Raw) : Except String CNF := do
  let (n,rows) := raw
  let clauses ← rows.mapM (fun row => row.mapM (fun (i,bit) =>
    if fit : i<n then pure (⟨⟨i,fit⟩,bit⟩ : Literal n) else throw "invalid clause variable"))
  pure ⟨n,clauses⟩

private def profile (f : CNF) : Json :=
  let target := SatIndependentSet.output f
  let e := SatIndependentSet.witnesses f
  let fields := SubsetBounds.parameters .independent target
  let edges := (FiniteGraphCounts.edges target.graph.adjacent).map (fun a => [a.1.val,a.2.val])
  let forward := (List.range (2^f.n)).filterMap (fun u =>
    let w := values f.n u
    if yes : SatSubsetSum.satTruth f w=true then
      let b := e.encode ⟨w,(PalomarBridge.satisfied_iff_all f w).mpr yes⟩
      some [u,BitCodes.encode target.graph.n b.val,BitCodes.encode f.n (e.decode b).val]
    else none)
  let complete : Bool := decide (target.graph.n≤10)
  let reverse := if complete then (List.range (2^target.graph.n)).filterMap (fun u =>
    let w := values target.graph.n u
    let _ := validDecision .independent target w
    if yes : SubsetDuality.valid .independent target w then
      let a := e.decode ⟨w,yes⟩
      some [u,BitCodes.encode f.n a.val,BitCodes.encode target.graph.n (e.encode a).val]
    else none) else []
  Json.mkObj [("vertices",toJson fields.vertices),("edges",toJson edges),("edge_count",toJson fields.edges),
    ("threshold",toJson fields.threshold),("threshold_bits",toJson fields.thresholdBits),
    ("vertex_id_bits",toJson fields.vertexIdBits),("witness_bits",toJson fields.witnessBits),
    ("at_most",toJson fields.atMost),("forward",toJson forward),("reverse",toJson reverse),
    ("target_worlds",toJson (if complete then 2^target.graph.n else 0))]

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected a local-tuple graph fixture path")
  let source ← IO.FS.readFile input
  let raws ← IO.ofExcept (Json.parse source >>= fromJson? (α:=List Raw))
  let out ← IO.getStdout
  for raw in raws do
    let f ← IO.ofExcept (parse raw)
    out.putStrLn (profile f).compress
  out.flush
