import Lean.Elab.Deriving.FromToJson
import NPFormal.Testing.BooleanWitnessFixtures
import PartitionSum
set_option autoImplicit false
open Lean NPFormal Testing.BooleanWitnessFixtures

structure PartitionCase where
  id : String
  items : List Int
  bits : Nat
  label : String
  deriving FromJson

structure PartitionInventory where
  schema_version : Nat
  cases : List Json
  deriving FromJson

def parsePartition (c : PartitionCase) : Except String PartitionSum.Instance := do
  if !c.items.all (fun a => decide (0<a)) then throw "partition items must be positive"
  let n := c.items.length
  let items := fun i : Fin n => (c.items.getD i.val 0).toNat
  if valid : 0<c.bits ∧ (∀ i, items i<2^c.bits) ∧ (∀ i, 0<items i) then
    return ⟨n,items,c.bits,valid.1,valid.2.1,valid.2.2⟩
  else throw "partition fields do not fit"

def phaseData : {n : Nat} → (Fin n → Nat) → Json
  | 0,_ => Json.null
  | n+1,items =>
    let e := PartitionCore.phaseWitnesses items
    let inputs := (FiniteModels.filterEnumeration (CanonicalColumns.columns (n+1))
      (PartitionCore.truth items)).product BooleanGadgets.boolEnumeration
    let forward := inputs.values.map (fun source =>
      let image := e.encode source
      let back := e.decode image
      Json.mkObj [("source",toJson (values source.1.val)),("tag",toJson source.2),
        ("image",toJson (values image.val)),("back",toJson (values back.1.val)),("back_tag",toJson back.2)])
    let backward := (FiniteModels.filterEnumeration (CanonicalColumns.columns (n+1))
      (PartitionCore.raw items)).values.map (fun target =>
        let source := e.decode target
        Json.mkObj [("target",toJson (values target.val)),("decoded",toJson (values source.1.val)),
          ("tag",toJson source.2),("back",toJson (values (e.encode source).val))])
    Json.mkObj [("forward",toJson forward),("backward",toJson backward)]

def emitPartition (input : Json) (p : PartitionSum.Instance) : IO Unit := do
  let q := PartitionSum.output p
  let forward := ((List.range (2^p.n)).map (fun u =>
    Json.mkObj [("u",toJson u),("accepted",toJson (PartitionCore.truth p.items (bits p.n u))),
      ("raw",toJson (PartitionCore.raw p.items (bits p.n u)))])).toArray
  let parameters := Json.mkObj [("n",toJson q.n),("items",toJson ((List.finRange q.n).map q.items)),
    ("target",toJson q.target),("item_bits",toJson q.itemBits),("target_bits",toJson q.targetBits),
    ("payload",toJson (PartitionSum.payload p))]
  emit [("case",input),("valid_input",toJson true),("parameters",parameters),
      ("source_raw_count",toJson (CountCubes.count (PartitionCore.raw p.items))),
      ("source_normalized_count",toJson (CountCubes.count (PartitionCore.truth p.items))),
      ("target_count",toJson (CountCubes.count (NumericILP.sumTruth q))),
      ("phase",phaseData p.items)] (NumericILP.sumTruth q) (PartitionSum.witnesses p)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (PartitionCore.truth p.items))
    (fun source => toJson (values source.val)) forward

def main (args : List String) : IO Unit := do
  let path ← IO.ofExcept (match args.head? with | some p => .ok p | none => .error "partition inventory required")
  let raw ← IO.FS.readFile path
  let parsed ← IO.ofExcept (Json.parse raw)
  let inventory ← IO.ofExcept (fromJson? parsed : Except String PartitionInventory)
  if inventory.schema_version != 1 then throw (IO.userError "unsupported partition inventory")
  for input in inventory.cases do
    match (do
      let c ← (fromJson? input : Except String PartitionCase)
      if c.items.length>6 then throw "partition complete worlds exceed six bits"
      parsePartition c) with
    | .error message => IO.println (Json.mkObj [("case",input),("valid_input",toJson false),("error",toJson message)]).compress
    | .ok p => emitPartition input p
