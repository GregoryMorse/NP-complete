import NPFormal.Testing.ZeroFixtureSupport
import NPFormal.Numeric.SingleAnchor
import NPFormal.Numeric.BalancedMarkers
import NPFormal.Numeric.PartitionForward
import NPFormal.Numeric.PartitionPolicy
import NPFormal.Numeric.PartitionVectors
set_option autoImplicit false
open Lean NPFormal Testing.BooleanWitnessFixtures PartitionFixtureSupport ZeroFixtureSupport

def emitZero (input : Json) (p : NumericILP.SumInstance) : IO Unit := do
  emitSumMap input p
  emitAnchorMap input p "zero_portfolio" (PartitionForward.output p) (PartitionForward.witnesses p)
  let production := PartitionPolicy.output p
  let vector := PartitionVectors.vector p
  if production.n != vector.1 || production.itemBits != vector.2 then
    throw (IO.userError "production closed vector differs from actual output")
  emitAnchorMap input p "production_portfolio" production (PartitionPolicy.witnesses p)
  let q := ZeroSum.output p
  let positive := ZeroSum.positive_items p
  emitAnchorMap input p "zero_reference" (AnchorPartition.output q positive)
    ((ZeroSum.witnesses p).trans (AnchorPartition.witnesses q positive))
  if q.target≤PartitionCore.mass q.items then
    if low : 2*q.target<PartitionCore.mass q.items then
      emitAnchorMap input p "zero_single" (SingleAnchor.lowOutput q positive low)
        ((ZeroSum.witnesses p).trans (SingleAnchor.lowOrdinary q positive low))
    else if high : PartitionCore.mass q.items<2*q.target then
      emitAnchorMap input p "zero_single" (SingleAnchor.highOutput q positive high)
        ((ZeroSum.witnesses p).trans (SingleAnchor.highOrdinary q positive high))
  if balanced : PartitionCore.mass q.items=2*q.target then
    emitAnchorMap input p "zero_parity2" (BalancedMarkers.output q positive 2 (by decide))
      ((ZeroSum.witnesses p).trans (BalancedMarkers.witnesses q positive 2 (by decide) balanced))

def main (args : List String) : IO Unit := do
  let path ← IO.ofExcept (match args.head? with | some p => .ok p | none => .error "zero inventory required")
  let parsed ← IO.ofExcept (Json.parse (← IO.FS.readFile path))
  let inventory ← IO.ofExcept (fromJson? parsed : Except String AnchorInventory)
  if inventory.schema_version != 1 then throw (IO.userError "unsupported zero inventory")
  let start ← IO.ofExcept (match args[1]?.bind String.toNat? with
    | some n => .ok n | none => .error "batch start required")
  let amount ← IO.ofExcept (match args[2]?.bind String.toNat? with
    | some n => .ok n | none => .error "batch length required")
  if args.length != 3 ∨ amount=0 ∨ inventory.cases.length<start+amount then
    throw (IO.userError "invalid zero replay batch")
  for input in (inventory.cases.drop start).take amount do
    match (do
      let c ← (fromJson? input : Except String AnchorCase)
      if c.items.length>6 then throw "complete source worlds exceed six bits"
      parseSum c) with
    | .error message => IO.println (Json.mkObj [("case",input),("valid_input",toJson false),("error",toJson message)]).compress
    | .ok p => emitZero input p
