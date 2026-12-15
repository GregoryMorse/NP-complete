import SetMaps
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SetProbes
open Lean SetBasis SetMaps

def accepts {n : Nat} (m : Mode) (bound : Int) (xs : List (Group n)) (w : Group n) : Bool :=
  let hits := fun a : Group n => width (fun i => a i && w i)
  match m with
  | .coverage | .hitSets => decide ((chosen w : Int) ≤ bound) && xs.all fun a => hits a > 0
  | .exactSets => xs.all fun a => hits a == 1
  | .pack => decide (bound ≤ (VertexSubsets.card w : Int)) && xs.all fun a => hits a ≤ 1

def packet (m : Mode) (bound : Int) (p : (destination m).Instance) : Json :=
  let out := groups m ((optimize m).map p)
  let words := (List.range (2 ^ out.1)).filter fun mask =>
    accepts m bound out.2 (fun i => mask.testBit i.val)
  let rows := out.2.map fun a => ((List.finRange out.1).filter a).map Fin.val
  Json.mkObj [("size",toJson (cost out)), ("groups",toJson rows), ("n",toJson out.1),
              ("words",toJson words)]

def parse (xs : List Nat) : Except String Json :=
  match xs with
  | d::n::k::masks =>
    let b := (k : Int) - 1
    let row : Fin masks.length → Fin n → Bool := fun i j => (masks.get i).testBit j.val
    match d with
    | 0 => .ok (packet .coverage b (⟨masks.length, n, row, b⟩ : SetInstance))
    | 1 => .ok (packet .hitSets b (⟨n, masks.length, fun i e => row e i, b⟩ : SetInstance))
    | 2 => .ok (packet .exactSets b (⟨masks.length, n, fun i e => row e i⟩ : IndexedExactCover.Instance))
    | 3 => .ok (packet .pack b (⟨masks.length, n, fun i e => row e i, b⟩ : SetPackingBridge.Instance))
    | _ => .error "Invalid mode"
  | _ => .error "Missing set header"

def replay (file : String) : IO Unit := do
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  let cases ← IO.ofExcept (fromJson? (α := List (List Nat)) json)
  for xs in cases do
    let result ← IO.ofExcept (parse xs)
    IO.println result.compress

end NPFormal.SetProbes
