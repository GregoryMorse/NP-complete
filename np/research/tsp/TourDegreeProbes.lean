import TourDegreeCounter
import TourArithmeticProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.TourDegreeProbes
open Lean FunctionalBlocks GuardedPrograms

def replay (n : Nat) (narrow : Bool) (encoding : String) : IO Unit := do
  let inputs := (PermutationMatrix.pairs n).length
  let seed := Script.pure (WordCircuits.falsePrefix inputs)
  let p := match encoding with
    | "direct" => TourDegreeRows.append (n:=n) seed narrow
    | "counter" => TourDegreeCounter.append (n:=n) seed
    | _ => TourDegreeCounter.automatic (n:=n) seed narrow
  let tape := (rows p.script).map (fun c => c.map TourArithmeticProbes.signed)
  IO.println (Json.mkObj [("n",toJson n),("narrow",toJson narrow),("encoding",toJson encoding),("variables",toJson p.dimension),
    ("prefix",toJson tape)]).compress

end NPFormal.TourDegreeProbes
