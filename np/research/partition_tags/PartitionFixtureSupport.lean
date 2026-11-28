import Lean.Elab.Deriving.FromToJson
import NPFormal.Testing.BooleanWitnessFixtures
import NPFormal.PartitionSum
import CachedNumeric
import MaskColumns
set_option autoImplicit false
namespace NPFormal.PartitionFixtureSupport
open Lean Testing.BooleanWitnessFixtures

structure AnchorCase where
  id : String
  items : List Int
  bits : Nat
  target : Nat
  target_bits : Nat
  label : String
  deriving FromJson

structure AnchorInventory where
  schema_version : Nat
  cases : List Json
  deriving FromJson

def parseAnchor (c : AnchorCase) : Except String {p : NumericILP.SumInstance // ∀ i,0<p.items i} := do
  if !c.items.all (fun a => decide (0<a)) then throw "positive source items required"
  let n := c.items.length
  let items := fun i : Fin n => (c.items.getD i.val 0).toNat
  if valid : 0<c.bits ∧ 0<c.target_bits ∧ (∀ i,items i<2^c.bits) ∧
      c.target<2^c.target_bits ∧ (∀ i,0<items i) then
    return ⟨⟨n,items,c.target,c.bits,c.target_bits,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2.1⟩,valid.2.2.2.2⟩
  else throw "declared source fields do not fit"

def anchorPhase : {n : Nat} → (Fin n → Nat) → Json
  | 0,_ => Json.null
  | n+1,items =>
    let e := PartitionCore.phaseWitnesses items
    let inputs := (FiniteModels.filterEnumeration (MaskColumns.columns (n+1))
      (PartitionCore.truth items)).product BooleanGadgets.boolEnumeration
    let forward := inputs.values.map (fun source =>
      let image := e.encode source
      let back := e.decode image
      Json.mkObj [("source",toJson (values source.1.val)),("tag",toJson source.2),
        ("image",toJson (values image.val)),("back",toJson (values back.1.val)),("back_tag",toJson back.2)])
    let backward := (FiniteModels.filterEnumeration (MaskColumns.columns (n+1))
      (PartitionCore.raw items)).values.map (fun target =>
        let source := e.decode target
        Json.mkObj [("target",toJson (values target.val)),("decoded",toJson (values source.1.val)),
          ("tag",toJson source.2),("back",toJson (values (e.encode source).val))])
    Json.mkObj [("forward",toJson forward),("backward",toJson backward)]

def emitAnchorMap (input : Json) (p : NumericILP.SumInstance) (route : String)
    (q : PartitionSum.Instance)
    (e : WitnessEquiv (Solutions NumericILP.sumProblem p) (Solutions PartitionSum.problem q)) : IO Unit := do
  let e := e.trans (CachedNumeric.partitionWitnesses q)
  let q := CachedNumeric.partition q
  let parameters := Json.mkObj [("n",toJson q.n),("items",toJson ((List.finRange q.n).map q.items)),
    ("item_bits",toJson q.itemBits),("payload",toJson (q.n*q.itemBits))]
  let forward := ((List.range (2^p.n)).map (fun u => Json.mkObj
    [("u",toJson u),("accepted",toJson (NumericILP.sumTruth p (bits p.n u)))])).toArray
  emit [("case",input),("valid_input",toJson true),("route",toJson route),("parameters",parameters),
      ("source_count",toJson (MaskColumns.count (NumericILP.sumTruth p))),
      ("target_count",toJson (MaskColumns.count (PartitionCore.truth q.items))),
      ("raw_count",toJson (MaskColumns.count (PartitionCore.raw q.items))),
      ("phase",anchorPhase q.items)] (PartitionCore.truth q.items) e
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (NumericILP.sumTruth p))
    (fun source => toJson (values source.val)) forward


end NPFormal.PartitionFixtureSupport
