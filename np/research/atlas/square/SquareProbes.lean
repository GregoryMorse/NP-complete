import SquareMinimum
import NPFormal.Testing.NumericRouteProbes

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SquareProbes
open Lean

def literal (n : Nat) (i : Int) : Except String (Literal n) :=
  if h : i.natAbs - 1 < n then
    if i = 0 then .error "zero literal" else .ok ⟨⟨i.natAbs-1,h⟩,decide (i>0)⟩
  else .error "literal out of range"

def trial (p : CNF) (mask : Nat) : Json :=
  let w : Fin p.n → Bool := fun i => mask.testBit i.val
  if sat : p.clauses.all (fun c => c.any (fun l => l.eval w)) = true then
    let eq := SquareCut.witnesses p
    let y := eq.encode ⟨w,(PalomarBridge.satisfied_iff_all p w).mpr sat⟩
    let back := eq.decode y
    Json.mkObj [("cut",toJson (List.ofFn (show Fin (SquareCut.output p).n → Bool from y.val))),
      ("back",toJson (List.ofFn (show Fin p.n → Bool from back.val)))]
  else Json.null

def packet (n : Nat) (input : List (List Int)) : Except String Json := do
  let cs ← input.mapM (fun r => r.mapM (literal n))
  let p : CNF := ⟨n,cs⟩
  let q := SquareCut.output p
  let cases := if n ≤ 4 then List.range (2^n) else [0,2^n-1]
  return Json.mkObj [("original", NumericRouteProbes.dataCNF p),
    ("vertices", toJson q.n), ("edges", toJson (SatCutSimple.keys q.edges)),
    ("threshold", toJson q.threshold), ("trials", toJson (cases.map (trial p)))]

def replay (path : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cases ← IO.ofExcept (fromJson? (α := List (Nat × List (List Int))) json)
  for (n,cs) in cases do
    let result ← IO.ofExcept (packet n cs)
    IO.println result.compress

end NPFormal.SquareProbes
