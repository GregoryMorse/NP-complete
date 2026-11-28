import NPFormal.TwoBitAddition.Bounds
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

private def literal (l : NPFormal.GadgetSubstitution.Signed (Fin 8)) : Int :=
  if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)

def main : IO Unit := do
  let rows := NPFormal.TwoBitAddition.construction.map (List.map literal)
  let equiv := NPFormal.TwoBitAddition.ordinaryWitnesses
  let strict := NPFormal.TwoBitAddition.strictWitnesses
  let inputs := (NPFormal.CanonicalColumns.columns 4).values
  let exactSources := inputs.map (fun source =>
    [NPFormal.BitCodes.encode 4 source,
     NPFormal.BitCodes.encode 8 (equiv.encode source).val,
     NPFormal.BitCodes.encode 4 (equiv.decode (equiv.encode source))])
  let strictSources := inputs.flatMap (fun source => [false,true].map (fun tag =>
    let model := strict.encode (source,tag)
    let decoded := strict.decode model
    [NPFormal.BitCodes.encode 4 source,tag.toNat,
     NPFormal.BitCodes.encode 9 model.val,
     NPFormal.BitCodes.encode 4 decoded.1,decoded.2.toNat]))
  let exactTargets := (NPFormal.OrdinaryCNF.enumeration
    (NPFormal.FiniteCNF.formula 8 NPFormal.TwoBitAddition.construction)).values.map (fun model =>
      [NPFormal.BitCodes.encode 8 model.val,
       NPFormal.BitCodes.encode 4 (equiv.decode model),
       NPFormal.BitCodes.encode 8 (equiv.encode (equiv.decode model)).val])
  let strictTargets := (NPFormal.OrdinaryCNF.enumeration (NPFormal.OrdinaryPadding.output
    (NPFormal.FiniteCNF.formula 8 NPFormal.TwoBitAddition.construction))).values.map (fun model =>
      let decoded := strict.decode model
      [NPFormal.BitCodes.encode 9 model.val,
       NPFormal.BitCodes.encode 4 decoded.1,decoded.2.toNat,
       NPFormal.BitCodes.encode 9 (strict.encode decoded).val])
  IO.println (Lean.Json.compress (Lean.Json.mkObj
    [("rows",Lean.toJson rows),("exact_sources",Lean.toJson exactSources),
     ("strict_sources",Lean.toJson strictSources),("exact_targets",Lean.toJson exactTargets),
     ("strict_targets",Lean.toJson strictTargets)]))
