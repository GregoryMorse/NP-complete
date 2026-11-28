import NPFormal
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer

open NPFormal Lean

def bitVectors : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => [false,true].flatMap (fun b => (bitVectors n).map (List.cons b))

/-- Cross-language fixtures. These executions supplement the kernel proofs;
they do not replace them or prove the Python interpreter correct. -/
def main : IO Unit := do
  for width in List.range 9 do
    for input in bitVectors width do
      for aux in bitVectors (width - 3) do
        IO.println (Json.mkObj [
          ("width", toJson width), ("input", toJson input), ("aux", toJson aux),
          ("canonical", toJson (prefixValues input)),
          ("clauses", toJson (emitted input aux))]).compress
