import AtlasLinear
import Lean.Data.Json

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasLinearProbes
open Lean PseudoBooleanBridge AtlasLinear

def sense (i : Nat) : Sense :=
  if i = 0 then .upper else if i = 1 then .lower else .equal

def row (n : Nat) (r : Nat × List Int) : BinaryILP.Row n :=
  ⟨fun i => r.2[i.val]?.getD 0, r.2.getLast?.getD 0⟩

def input (n : Nat) (xs : List (Nat × List Int)) : Instance :=
  ⟨BinaryILP.pack n (xs.map (row n)),
    fun i => sense (xs[i.val]?.map Prod.fst |>.getD 0)⟩

def data (p : Instance) : Json :=
  toJson ((tape p).map (fun r =>
    let k : Nat := match r.1 with | .upper => 0 | .lower => 1 | .equal => 2
    (k, List.ofFn r.2.coefficient ++ [r.2.rhs])))

def packet (n : Nat) (xs : List (Nat × List Int)) : Json :=
  let p := input n xs
  let q := out p
  let mask := if n ≤ 8 then (List.range (2^n)).map (fun i =>
    (tape q).all (fun r => decide (relation r.1 (r.2.lhs (fun j => i.testBit j.val)) r.2.rhs))) else []
  Json.mkObj [("original", data p), ("simplified", data q), ("truth", toJson mask),
    ("prices", toJson [q.base.rows.length, BinaryILP.nonzeros q.base, q.base.rhsBits])]

def replay (path : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let cases ← IO.ofExcept (fromJson? (α := List (Nat × List (Nat × List Int))) json)
  for (n,cs) in cases do
    IO.println (packet n cs).compress

end NPFormal.AtlasLinearProbes
