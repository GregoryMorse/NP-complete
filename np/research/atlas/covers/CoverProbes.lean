import CoverTable
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverProbes
open Lean CoverSearch CoverLayout

def packet {n k : Nat} (l : Layout n k) (directed : Bool) (g : Adj n) : Json :=
  let q := CoverTable.run l directed g
  let ids {m : Nat} (es : List (Fin m × Fin m)) := es.map fun (i,j) => (i.val,j.val)
  Json.mkObj [("exists",toJson q.feasible),("arcs",toJson (ids q.used)),("edges",toJson (ids q.kept))]

def parse (xs : List Nat) : Except String Json :=
  match xs with
  | d::mode::s::t::rows =>
    let n := rows.length
    let g : Adj n := fun i j => (rows.get i).testBit j.val
    match mode with
    | 0 => .ok (packet (cycle n) (d == 1) g)
    | 1 => .ok (packet (free n) (d == 1) g)
    | 2 =>
      if h : s < n ∧ t < n then .ok (packet (fixed ⟨s,h.1⟩ ⟨t,h.2⟩) (d == 1) g)
      else .error "Endpoint outside the graph"
    | _ => .error "Invalid graph layout"
  | _ => .error "Missing graph header"

def replay (file : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let cases ← IO.ofExcept (fromJson? (α := List (List Nat)) json)
  for xs in cases do
    let result ← IO.ofExcept (parse xs)
    IO.println result.compress

end NPFormal.CoverProbes
