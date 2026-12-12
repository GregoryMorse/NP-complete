import CycleFrontier
import TourEdgeWitnesses
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.CycleFrontierProbes
open Lean
open TourEdgeWitnesses (Bits adj)

def replay (n mask depth : Nat) (positive : 0<n) : IO Unit := do
  let bits : Bits n := fun i => mask.testBit i.val
  let word := List.ofFn (BoundedFrontier.rounds (adj bits) ⟨0,positive⟩ depth)
  IO.println (Json.mkObj [("n",toJson n),("mask",toJson mask),("depth",toJson depth),
    ("reachable",toJson word)]).compress

end NPFormal.CycleFrontierProbes
