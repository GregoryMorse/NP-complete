import Lean.Data.Json
import NPFormal.ProjectedILPNarrow
open Lean NPFormal ProjectedILPNarrow

def main : IO Unit := do
  for h in List.range 9 do
    let p := BinaryILP.pack (h+3) ((rows h).map ProjectedILP.realizeRow)
    let e := witnesses h
    let inputs := ProjectedILP.xorEnumeration h
    let forward := inputs.values.map (fun source =>
      let model := e.encode source
      let restored := e.decode model
      [source.val.1.1.toNat+2*source.val.1.2.toNat,
       BitCodes.encode h source.val.2,
       BitCodes.encode (h+3) model.val,
       restored.val.1.1.toNat+2*restored.val.1.2.toNat,
       BitCodes.encode h restored.val.2])
    let backward := (ILPCountBounds.modelEnumeration p).values.map (fun target =>
      let source := e.decode target
      [BitCodes.encode (h+3) target.val,
       source.val.1.1.toNat+2*source.val.1.2.toNat,
       BitCodes.encode h source.val.2,
       BitCodes.encode (h+3) (e.encode source).val])
    let truth := (List.range (2^(h+3))).map (fun u => ILPCountBounds.truth p (TemplateBridge.world (h+3) u))
    IO.println (Json.mkObj [("h",toJson h),("variables",toJson p.n),
      ("rows",toJson (p.rows.map (fun r => (List.finRange p.n).map r.coefficient))),
      ("rhs",toJson (p.rows.map BinaryILP.Row.rhs)),("coefficient_bits",toJson p.coefficientBits),
      ("rhs_bits",toJson p.rhsBits),("nonzeros",toJson (BinaryILP.nonzeros p)),
      ("dense_payload_bits",toJson (BinaryILP.payload p)),("factor",toJson (2^h)),
      ("boundary_counts",toJson [ProjectedILP.fiberCount (rows h) false false,
        ProjectedILP.fiberCount (rows h) false true,ProjectedILP.fiberCount (rows h) true false,
        ProjectedILP.fiberCount (rows h) true true]),
      ("target_truth",toJson truth),("source_inverses",toJson forward),("target_inverses",toJson backward)]).compress
