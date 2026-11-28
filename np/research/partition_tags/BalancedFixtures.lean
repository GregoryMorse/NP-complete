import PartitionFixtureSupport
import BalancedMarkers
set_option autoImplicit false
open Lean NPFormal Testing.BooleanWitnessFixtures PartitionFixtureSupport

def emitUngated (input : Json) (p : NumericILP.SumInstance) (positive : ∀ i,0<p.items i) : IO Unit := do
  let q := BalancedMarkers.unscaled p positive
  let parameters := Json.mkObj [("n",toJson q.n),("items",toJson ((List.finRange q.n).map q.items)),
    ("item_bits",toJson q.itemBits),("payload",toJson (q.n*q.itemBits))]
  let sources := (List.range (2^p.n)).map (fun u => Json.mkObj
    [("u",toJson u),("accepted",toJson (NumericILP.sumTruth p (bits p.n u)))])
  let targets := (List.range (2^q.n)).map (fun u => Json.mkObj
    [("u",toJson u),("accepted",toJson (PartitionCore.truth q.items (bits q.n u))),
      ("raw",toJson (PartitionCore.raw q.items (bits q.n u)))])
  emitCounter parameters sources targets q
where
  emitCounter (parameters : Json) (sources targets : List Json) (q : PartitionSum.Instance) : IO Unit :=
    IO.println (Json.mkObj [("case",input),("valid_input",toJson true),("route",toJson "ungated_control"),
      ("parameters",parameters),("source_count",toJson (CountCubes.count (NumericILP.sumTruth p))),
      ("gap_count",toJson (CountCubes.count (fun w => decide (PartitionCore.weight p.items w=p.target+1)))),
      ("target_count",toJson (CountCubes.count (PartitionCore.truth q.items))),
      ("raw_count",toJson (CountCubes.count (PartitionCore.raw q.items))),
      ("forward",toJson sources),("targets",toJson targets)]).compress

def emitBalanced (input : Json) (p : NumericILP.SumInstance) (positive : ∀ i,0<p.items i)
    (balanced : PartitionCore.mass p.items=2*p.target) : IO Unit := do
  emitAnchorMap input p "parity2" (BalancedMarkers.output p positive 2 (by decide))
    (BalancedMarkers.witnesses p positive 2 (by decide) balanced)
  emitAnchorMap input p "parity3" (BalancedMarkers.output p positive 3 (by decide))
    (BalancedMarkers.witnesses p positive 3 (by decide) balanced)
  emitUngated input p positive
  let enumeration := CanonicalColumns.columns p.n
  if certified : enumeration.values.all (fun w => decide (PartitionCore.weight p.items w≠p.target+1))=true then
    have gap : ∀ w,PartitionCore.weight p.items w≠p.target+1 := fun w =>
      of_decide_eq_true ((List.all_eq_true.mp certified) w (enumeration.complete w))
    emitAnchorMap input p "gap" (BalancedMarkers.unscaled p positive)
      (BalancedMarkers.gapWitnesses p positive balanced gap)

def main (args : List String) : IO Unit := do
  let path ← IO.ofExcept (match args.head? with | some p => .ok p | none => .error "balanced inventory required")
  let raw ← IO.FS.readFile path
  let parsed ← IO.ofExcept (Json.parse raw)
  let inventory ← IO.ofExcept (fromJson? parsed : Except String AnchorInventory)
  if inventory.schema_version != 1 then throw (IO.userError "unsupported balanced inventory")
  for input in inventory.cases do
    match (do
      let c ← (fromJson? input : Except String AnchorCase)
      if c.items.length>6 then throw "complete source worlds exceed six bits"
      parseAnchor c) with
    | .error message => IO.println (Json.mkObj [("case",input),("valid_input",toJson false),("error",toJson message)]).compress
    | .ok p =>
      if balanced : PartitionCore.mass p.val.items=2*p.val.target then
        emitBalanced input p.val p.property balanced
      else
        IO.println (Json.mkObj [("case",input),("valid_input",toJson false),("error",toJson "balanced source required")]).compress
