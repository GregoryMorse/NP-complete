import NPFormal.Testing.SetPackingProbes
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal NPFormal.CSPRouteProbes NPFormal.SetPackingProbes
open NPFormal.SetPackingBridge

private abbrev Input := List (Nat × Nat × Int) × List Raw

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected bridge fixture path")
  let source ← IO.FS.readFile path
  let (graphs,packings) ← IO.ofExcept (Json.parse source >>= fromJson? (α:=Input))
  let out ← IO.getStdout
  let subset := subsetView .independent
  let incoming : ReductionRoute.Route (SubsetDuality.problem .independent) problem :=
    .cons toPacking.toUniform (.identity _)
  let outgoing : ReductionRoute.Route problem (SubsetDuality.problem .independent) :=
    .cons toIndependent.toUniform (.identity _)
  for (n,mask,k) in graphs do
    let p : SubsetDuality.Instance := ⟨Testing.SubsetCases.graph n mask,k⟩
    probes "SM02" incoming (fun _ => rfl) {subset with samples := [p]} packingView
    out.putStrLn ((counts (incidence p)).compress)
  for raw in packings do
    let p := fromRows raw
    probes "SM01" outgoing (fun _ => rfl) {packingView with samples := [p]} subset
    out.putStrLn ((subsetCounts (toIndependent.map p)).compress)
  out.flush
