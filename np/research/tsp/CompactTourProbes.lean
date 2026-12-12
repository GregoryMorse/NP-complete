import CompactTourCNF
import TourCNFProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.CompactTourProbes
open Lean

def replay (narrow : Bool) (g : WeightedTours.Instance) (samples : Option (List Nat)) : IO Unit := do
  let built := CompactTourCNF.compile g narrow
  let ordered := match samples with
    | none => TourCNFProbes.all g
    | some codes => codes.filterMap (TourCNFProbes.order g)
  let pairs := ordered.map fun x =>
    let dest := built.witnesses.encode x
    Json.arr #[TourCNFProbes.tour g x,toJson (List.ofFn dest.val),
      TourCNFProbes.tour g (built.witnesses.decode dest)]
  IO.println (Json.mkObj [("source",TourCNFProbes.packet g),("target",NumericRouteProbes.dataCNF built.formula),
    ("witnesses",toJson pairs)]).compress

end NPFormal.CompactTourProbes
