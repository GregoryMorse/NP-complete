import Lean.Elab.Deriving.FromToJson
import NPFormal.Testing.BooleanWitnessFixtures
import NPFormal.PartitionPacked
set_option autoImplicit false
open Lean NPFormal Testing.BooleanWitnessFixtures

structure NormalizationCase where
  id : String
  kind : String
  items : List Int
  bits : Nat
  label : String
  target : Nat
  target_bits : Nat
  deriving FromJson

structure NormalizationInventory where
  schema_version : Nat
  cases : List Json
  deriving FromJson

def parsePartition (c : NormalizationCase) : Except String PartitionSum.Instance := do
  if !c.items.all (fun a => decide (0<a)) then throw "partition items must be positive"
  let n := c.items.length
  let items := fun i : Fin n => (c.items.getD i.val 0).toNat
  if valid : 0<c.bits ∧ (∀ i, items i<2^c.bits) ∧ (∀ i, 0<items i) then
    return ⟨n,items,c.bits,valid.1,valid.2.1,valid.2.2⟩
  else throw "partition fields do not fit"

def parseSum (c : NormalizationCase) : Except String NumericILP.SumInstance := do
  if !c.items.all (fun a => decide (0≤a)) then throw "subset sum items must be nonnegative"
  let n := c.items.length
  let items := fun i : Fin n => (c.items.getD i.val 0).toNat
  if valid : 0<c.bits ∧ 0<c.target_bits ∧ (∀ i, items i<2^c.bits) ∧ c.target<2^c.target_bits then
    return ⟨n,items,c.target,c.bits,c.target_bits,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2⟩
  else throw "subset sum fields do not fit"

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

def parameters (q : NumericILP.SumInstance) : Json := Json.mkObj
  [("n",toJson q.n),("items",toJson (SumNormalize.itemData q)),("target",toJson q.target),
   ("item_bits",toJson q.itemBits),("target_bits",toJson q.targetBits),
   ("payload",toJson (SumNormalize.payload q))]

def emitPartitionMap (input : Json) (p : PartitionSum.Instance) (route : String)
    (q : NumericILP.SumInstance)
    (e : WitnessEquiv (Solutions PartitionSum.problem p) (Solutions NumericILP.sumProblem q)) : IO Unit := do
  let forward := ((List.range (2^p.n)).map (fun u =>
    Json.mkObj [("u",toJson u),("accepted",toJson (PartitionCore.truth p.items (bits p.n u))),
      ("raw",toJson (PartitionCore.raw p.items (bits p.n u)))])).toArray
  emit [("case",input),("valid_input",toJson true),("route",toJson route),
      ("parameters",parameters q),
      ("source_raw_count",toJson (CountCubes.count (PartitionCore.raw p.items))),
      ("source_normalized_count",toJson (CountCubes.count (PartitionCore.truth p.items))),
      ("target_count",toJson (CountCubes.count (NumericILP.sumTruth q))),
      ("phase",phaseData p.items)] (NumericILP.sumTruth q) e
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (PartitionCore.truth p.items))
    (fun source => toJson (values source.val)) forward

def emitPartition (input : Json) (p : PartitionSum.Instance) (packed : Bool) : IO Unit :=
  if packed then emitPartitionMap input p "packed" (PartitionPacked.output p) (PartitionPacked.witnesses p)
  else emitPartitionMap input p "reference" (PartitionSum.output p) (PartitionSum.witnesses p)

def emitSum (input : Json) (p : NumericILP.SumInstance) : IO Unit := do
  let q := SumResolve.output p
  let forward := ((List.range (2^p.n)).map (fun u => Json.mkObj
    [("u",toJson u),("accepted",toJson (NumericILP.sumTruth p (bits p.n u)))])).toArray
  emit [("case",input),("valid_input",toJson true),("route",toJson "packed"),("parameters",parameters q),
      ("source_raw_count",toJson (CountCubes.count (NumericILP.sumTruth p))),
      ("source_normalized_count",toJson (CountCubes.count (NumericILP.sumTruth p))),
      ("target_count",toJson (CountCubes.count (NumericILP.sumTruth q))),
      ("phase",Json.null)] (NumericILP.sumTruth q) (SumResolve.witnesses p)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (NumericILP.sumTruth p))
    (fun source => toJson (values source.val)) forward

def invalid (input : Json) (message : String) : IO Unit :=
  IO.println (Json.mkObj [("case",input),("valid_input",toJson false),("error",toJson message)]).compress

def main (args : List String) : IO Unit := do
  let path ← IO.ofExcept (match args.head? with | some p => .ok p | none => .error "normalization inventory required")
  let raw ← IO.FS.readFile path
  let parsed ← IO.ofExcept (Json.parse raw)
  let inventory ← IO.ofExcept (fromJson? parsed : Except String NormalizationInventory)
  if inventory.schema_version != 1 then throw (IO.userError "unsupported normalization inventory")
  for input in inventory.cases do
    match (do
      let c ← (fromJson? input : Except String NormalizationCase)
      if c.items.length>6 then throw "complete worlds exceed six bits"
      if c.kind != "partition" && c.kind != "sum" then throw "unknown source kind"
      return c) with
    | .error message => invalid input message
    | .ok c =>
      if c.kind=="partition" then
        match parsePartition c with
        | .error message => invalid input message
        | .ok p => emitPartition input p false;emitPartition input p true
      else
        match parseSum c with
        | .error message => invalid input message
        | .ok p => emitSum input p
