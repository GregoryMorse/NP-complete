import PartitionBinaryCNF
import PartitionProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192

namespace NPFormal.PartitionBinaryProbes
open Lean ReductionRoute CSPRouteProbes CliquePartitionWords

def direct (id : String) (narrow : Bool) (cases : List CliquePartitionWords.Instance) : IO Unit := do
  let view := PartitionProbes.partitionView cases
  for p in cases do
    let built := PartitionBinaryCNF.build p narrow
    let f := built.target
    let pairs := if view.worlds p≤4096 then (view.models p).map (fun w =>
      let out := built.witnesses.encode w
      Json.arr #[view.word p w,toJson (List.ofFn out.val),view.word p (built.witnesses.decode out)])
      else []
    IO.println (Json.mkObj [("id",toJson id),("source",view.data p),("target",NumericRouteProbes.dataCNF f),
      ("witnesses",toJson pairs)]).compress

/-- Replay the source round trip of the actual composed witness map. The direct
    probes check the complete first clause tape, including variable IDs. -/
def route {P : Problem} (id : String) (path : Route problem P)
    (one : ∀ a,(factorTrace path a).prod=1) (cases : List CliquePartitionWords.Instance) : IO Unit := do
  let view := PartitionProbes.partitionView cases
  for p in cases do
    let codec := exactWitnesses path p (one p)
    let pairs := (view.models p).map (fun w =>
      (view.word p w,view.word p (codec.decode (codec.encode w))))
    IO.println (Json.mkObj [("id",toJson id),("source",view.data p),
      ("factors",toJson (factorTrace path p)),("inverse",toJson pairs)]).compress

end NPFormal.PartitionBinaryProbes
