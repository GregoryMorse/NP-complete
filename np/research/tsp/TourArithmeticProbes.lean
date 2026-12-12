import TourArithmetic
import SortedTourProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.TourArithmeticProbes
open Lean GadgetSubstitution FunctionalBlocks GuardedPrograms

def signed {n : Nat} (l : Signed (Fin n)) : Int :=
  if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)

def replay (n b seed budget : Nat) (positive : 0<b) : IO Unit := do
  let g := SortedTourProbes.weights n b seed budget positive
  let inputs := (PermutationMatrix.pairs n).length
  let s := Script.pure (WordCircuits.falsePrefix inputs)
  let result := TourArithmetic.append g s (helper inputs 1 0)
  IO.println (Json.mkObj [("n",toJson n),("bits",toJson b),("seed",toJson seed),("budget",toJson budget),
    ("variables",toJson result.1),("width",toJson (TourArithmetic.width g)),
    ("suffix",toJson (((rows result.2).drop 1).map (fun c => c.map signed)))]).compress

end NPFormal.TourArithmeticProbes
