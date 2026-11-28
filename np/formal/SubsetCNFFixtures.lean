import NPFormal.GraphSubset.ResolvedSubsetCardinality
import NPFormal.Testing.SubsetCases
import NPFormal.Testing.NumericRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.SubsetDuality NPFormal.Testing.SubsetCases

private def kinds : List Kind := [.independent,.cover,.clique]

private def profile (kind : Kind) (n mask : Nat) (bound : Int) : Json :=
  let p : Instance := ⟨graph n mask,bound⟩
  let r := ResolvedSubsetCardinality.reduction kind
  let q := r.map p
  let coding := r.witnesses p
  let forward := (List.range (2^n)).filterMap (fun u =>
    let w := values n u
    let _ := validDecision kind p w
    if yes : valid kind p w then
      let b := coding.encode ⟨w,yes⟩
      some [u,BitCodes.encode q.n b.val,BitCodes.encode n (coding.decode b).val]
    else none)
  let complete : Bool := decide (q.n≤12)
  let reverse := if complete then (List.range (2^q.n)).filterMap (fun v =>
    let w := values q.n v
    if yes : SatSubsetSum.satTruth q w=true then
      let b : Solutions satProblem q := ⟨w,(PalomarBridge.satisfied_iff_all q w).mpr yes⟩
      let a := coding.decode b
      some [v,BitCodes.encode n a.val,BitCodes.encode q.n (coding.encode a).val]
    else none) else []
  Json.mkObj [("compiler",NumericRouteProbes.dataCNF q),("forward",toJson forward),
    ("reverse",toJson reverse),("target_worlds",toJson (if complete then 2^q.n else 0)),
    ("complete",toJson complete)]

private abbrev Raw := Nat × Nat × Int

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected graph-subset fixture path")
  let source ← IO.FS.readFile input
  let profiles ← IO.ofExcept (Json.parse source >>= fromJson? (α:=List Raw))
  let out ← IO.getStdout
  for (n,mask,bound) in profiles do
    for kind in kinds do
      out.putStrLn (profile kind n mask bound).compress
  out.flush
