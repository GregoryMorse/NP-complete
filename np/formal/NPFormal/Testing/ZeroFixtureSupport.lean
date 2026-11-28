import NPFormal.Testing.PartitionFixtureSupport
import NPFormal.Numeric.ZeroSum
set_option autoImplicit false
namespace NPFormal.ZeroFixtureSupport
open Lean Testing.BooleanWitnessFixtures PartitionFixtureSupport

def parseSum (c : AnchorCase) : Except String NumericILP.SumInstance := do
  if !c.items.all (fun a => decide (0≤a)) then throw "nonnegative source items required"
  let n := c.items.length
  let items := fun i : Fin n => (c.items.getD i.val 0).toNat
  if valid : 0<c.bits ∧ 0<c.target_bits ∧ (∀ i,items i<2^c.bits) ∧ c.target<2^c.target_bits then
    return ⟨n,items,c.target,c.bits,c.target_bits,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2⟩
  else throw "declared source fields do not fit"

def info (p : NumericILP.SumInstance) : Json :=
  Json.mkObj [("zeros",toJson (ZeroSum.zeroCount p)),("radius",toJson (ZeroSum.radius p)),
    ("base",toJson (ZeroSum.base p)),("tag_mass",toJson (ZeroSum.tagMass p))]

def emitSumMap (input : Json) (p : NumericILP.SumInstance) : IO Unit := do
  let q := ZeroSum.output p
  let e := (ZeroSum.witnesses p).trans (CachedNumeric.sumWitnesses q)
  let q := CachedNumeric.sum q
  let parameters := Json.mkObj [("n",toJson q.n),("items",toJson ((List.finRange q.n).map q.items)),
    ("target",toJson q.target),("item_bits",toJson q.itemBits),("target_bits",toJson q.targetBits),
    ("payload",toJson (SumFields.payload q))]
  let forward := ((List.range (2^p.n)).map (fun u => Json.mkObj
    [("u",toJson u),("accepted",toJson (NumericILP.sumTruth p (bits p.n u)))])).toArray
  emit [("case",input),("valid_input",toJson true),("route",toJson "zero_sum"),("parameters",parameters),
      ("zero_info",info p),("source_count",toJson (MaskColumns.count (NumericILP.sumTruth p))),
      ("target_count",toJson (MaskColumns.count (NumericILP.sumTruth q)))] (NumericILP.sumTruth q)
    e
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (NumericILP.sumTruth p))
    (fun source => toJson (values source.val)) forward

end NPFormal.ZeroFixtureSupport
