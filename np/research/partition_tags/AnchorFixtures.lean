import PartitionFixtureSupport
import SingleAnchor
set_option autoImplicit false
open Lean NPFormal Testing.BooleanWitnessFixtures PartitionFixtureSupport

def emitAnchor (input : Json) (p : NumericILP.SumInstance) (positive : ∀ i,0<p.items i) : IO Unit := do
  emitAnchorMap input p "reference" (AnchorPartition.output p positive) (AnchorPartition.witnesses p positive)
  if empty : p.n=0 then
    if zero : p.target=0 then
      emitAnchorMap input p "empty" SingleAnchor.emptyPartition (SingleAnchor.emptyOrdinary p empty zero)
  if p.target≤PartitionCore.mass p.items then
    if low : 2*p.target<PartitionCore.mass p.items then
      emitAnchorMap input p "single" (SingleAnchor.lowOutput p positive low) (SingleAnchor.lowOrdinary p positive low)
    else if high : PartitionCore.mass p.items<2*p.target then
      emitAnchorMap input p "single" (SingleAnchor.highOutput p positive high) (SingleAnchor.highOrdinary p positive high)

def main (args : List String) : IO Unit := do
  let path ← IO.ofExcept (match args.head? with | some p => .ok p | none => .error "anchor inventory required")
  let raw ← IO.FS.readFile path
  let parsed ← IO.ofExcept (Json.parse raw)
  let inventory ← IO.ofExcept (fromJson? parsed : Except String AnchorInventory)
  if inventory.schema_version != 1 then throw (IO.userError "unsupported anchor inventory")
  for input in inventory.cases do
    match (do
      let c ← (fromJson? input : Except String AnchorCase)
      if c.items.length>6 then throw "complete source worlds exceed six bits"
      parseAnchor c) with
    | .error message => IO.println (Json.mkObj [("case",input),("valid_input",toJson false),("error",toJson message)]).compress
    | .ok p => emitAnchor input p.val p.property
