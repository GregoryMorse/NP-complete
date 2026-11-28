import NPFormal.Testing.ZeroFixtureSupport
import NPFormal.Numeric.FreeThree
set_option autoImplicit false
open Lean NPFormal Testing.BooleanWitnessFixtures PartitionFixtureSupport

def main : IO Unit := do
  let input := Json.mkObj [("id",toJson "free-three"),("items",toJson ([0,0,0] : List Nat)),
    ("bits",toJson (1 : Nat)),("target",toJson (0 : Nat)),("target_bits",toJson (1 : Nat)),
    ("label",toJson "three-indexed-free-bits")]
  let p := FreeThree.source
  let q := CachedNumeric.sum FreeThree.output
  let e := FreeThree.witnesses.trans (CachedNumeric.sumWitnesses FreeThree.output)
  let parameters := Json.mkObj [("n",toJson q.n),("items",toJson ((List.finRange q.n).map q.items)),
    ("target",toJson q.target),("item_bits",toJson q.itemBits),("target_bits",toJson q.targetBits),
    ("payload",toJson (SumFields.payload q))]
  let forward := ((List.range (2^p.n)).map (fun u => Json.mkObj
    [("u",toJson u),("accepted",toJson (NumericILP.sumTruth p (bits p.n u)))])).toArray
  emit [("case",input),("valid_input",toJson true),("route",toJson "free_three_sum"),("parameters",parameters),
      ("source_count",toJson (MaskColumns.count (NumericILP.sumTruth p))),
      ("target_count",toJson (MaskColumns.count (NumericILP.sumTruth q)))] (NumericILP.sumTruth q) e
    (FiniteModels.filterEnumeration (MaskColumns.columns p.n) (NumericILP.sumTruth p))
    (fun source => toJson (values source.val)) forward
  emitAnchorMap input p "free_three_partition" FreeThree.partition FreeThree.partitionWitnesses
