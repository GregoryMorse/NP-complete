import AtlasPrices
import AtlasConflict
import NPFormal.Testing.NumericRouteProbes

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasBasisProbes
open Lean AtlasCNF

def literal (n : Nat) (i : Int) : Except String (Literal n) :=
  if h : i.natAbs - 1 < n then
    if i = 0 then .error "zero literal" else .ok ⟨⟨i.natAbs-1,h⟩,decide (i>0)⟩
  else .error "literal out of range"

def packet (n : Nat) (input : List (List Int)) : Except String Json := do
  let cs ← input.mapM (fun r => r.mapM (literal n))
  let p : CNF := ⟨n,cs⟩
  let rs := rows p
  let mask := if n ≤ 8 then (List.range (2^n)).map (fun i =>
    SatSubsetSum.satTruth (simplify p) (fun j => i.testBit j.val)) else []
  return Json.mkObj [("original", NumericRouteProbes.dataCNF p),
    ("simplified", NumericRouteProbes.dataCNF (simplify p)), ("truth", toJson mask),
    ("prices", toJson [rs.length,cost id rs,gateCount rs,wireCount rs,quboBits rs,partitionVertices rs])]

def replay (path : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cases ← IO.ofExcept (fromJson? (α := List (Nat × List (List Int))) json)
  for (n,cs) in cases do
    let result ← IO.ofExcept (packet n cs)
    IO.println result.compress

def conflictPacket (n mask : Nat) : Json :=
  let edges := ((AtlasConflict.allEdges n).zipIdx.filter
    (fun p => mask.testBit p.2)).map Prod.fst
  let q := ((AtlasConflict.compile n).map edges).val
  let truth := (List.range (2^n)).map fun i => SatSubsetSum.satTruth q (fun j => i.testBit j.val)
  Json.mkObj [("n", toJson n),("mask",toJson mask),("formula",NumericRouteProbes.dataCNF q),
    ("truth",toJson truth)]

def replayConflicts : IO Unit := do
  for n in List.range 9 do
    let size := 2^(n*(n-1)/2)
    for mask in if n ≤ 5 then List.range size else [0,size-1] do
      IO.println (conflictPacket n mask).compress

end NPFormal.AtlasBasisProbes
