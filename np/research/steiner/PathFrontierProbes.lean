import PathFrontierBound
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.PathFrontierProbes
open Lean

def replay (edges depth : Nat) : IO Unit := do
  let g := PathFrontierBound.track edges
  let word := List.ofFn (SteinerFrontier.rounds g (PathFrontierBound.full edges) depth)
  IO.println (Json.mkObj [("vertices",toJson g.n),("depth",toJson depth),("reached",toJson word)]).compress

end NPFormal.PathFrontierProbes
