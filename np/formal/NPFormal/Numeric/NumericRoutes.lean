import NPFormal.ReductionRoute
import NPFormal.Numeric.SatSubsetCosts
import NPFormal.Numeric.PartitionVectors
import NPFormal.PartitionPacked
import NPFormal.ModularILP
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.NumericRoutes
open NumericILP ReductionRoute

/-- The narrow endpoint carries its bound, so an arbitrary SAT output
cannot silently appear in a registered 3SAT step. -/
def threeSatProblem : Problem where
  Instance := {p : CNF // ∀ row∈p.clauses,row.length≤3}
  Witness p := Fin p.val.n → Bool
  valid p w := p.val.Satisfied w

def threeSatToSum : ParsimoniousReduction threeSatProblem sumProblem where
  map p := SatSubsetSum.output p.val
  witnesses p := SatSubsetSum.witnesses p.val

def ilpToThreeSat : ParsimoniousReduction BinaryILP.problem threeSatProblem where
  map p := ⟨ModularILP.output true p,ModularILP.bounded p⟩
  witnesses p := ModularILP.witnesses true p

def satPartition : Route satProblem PartitionSum.problem :=
  .cons SatSubsetSum.reduction.toUniform
    (.cons PartitionPolicy.reduction.toUniform (.identity _))

def satRawPartition : Route satProblem PartitionOrientation.problem :=
  .cons SatSubsetSum.reduction.toUniform
    (.cons PartitionPolicy.rawReduction (.identity _))

def partitionSAT (widthThree : Bool) : Route PartitionSum.problem satProblem :=
  .cons PartitionPacked.reduction.toUniform
    (.cons sumReduction.toUniform
      (.cons (ModularILP.reduction widthThree).toUniform (.identity _)))

def satKnapsack : Route satProblem knapsackProblem :=
  .cons SatSubsetSum.reduction.toUniform
    (.cons sumToKnapsackReduction.toUniform (.identity _))

def knapsackSAT (widthThree : Bool) : Route knapsackProblem satProblem :=
  .cons knapsackReduction.toUniform
    (.cons (ModularILP.reduction widthThree).toUniform (.identity _))

theorem sat_partition_map (p : CNF) :
    evaluate satPartition p=PartitionPolicy.output (SatSubsetSum.output p) := rfl

theorem sat_raw_partition_map (p : CNF) :
    evaluate satRawPartition p=evaluate satPartition p := rfl

theorem sat_partition_factor (p : CNF) : (factorTrace satPartition p).prod=1 := rfl

theorem sat_raw_partition_factor (p : CNF) :
    (factorTrace satRawPartition p).prod=PartitionOrientation.factor (evaluate satPartition p).n := by
  change (1 * (PartitionOrientation.factor (evaluate satPartition p).n * 1)) = _
  simp

theorem sat_raw_partition_division (p : CNF) :
    CountCubes.count (PartitionCore.raw (evaluate satRawPartition p).items) /
      (factorTrace satRawPartition p).prod = CountCubes.count (SatSubsetSum.satTruth p) := by
  rw [sat_raw_partition_factor, sat_raw_partition_map, sat_partition_map]
  exact (PartitionPolicy.raw_division (SatSubsetSum.output p)).trans (SatSubsetSum.count_eq p)

theorem partition_sat_factor (p : PartitionSum.Instance) (widthThree : Bool) :
    (factorTrace (partitionSAT widthThree) p).prod=1 := rfl

theorem sat_knapsack_factor (p : CNF) : (factorTrace satKnapsack p).prod=1 := rfl

theorem knapsack_sat_factor (p : KnapsackInstance) (widthThree : Bool) :
    (factorTrace (knapsackSAT widthThree) p).prod=1 := rfl

def satPartitionWitnesses (p : CNF) :
    WitnessEquiv (Solutions satProblem p) (Solutions PartitionSum.problem (evaluate satPartition p)) :=
  exactWitnesses satPartition p (sat_partition_factor p)

theorem sat_partition_payload (p : CNF) :
    PartitionForward.payload (evaluate satPartition p) =
      (PartitionVectors.vector (SatSubsetSum.output p)).1 *
        (PartitionVectors.vector (SatSubsetSum.output p)).2 := by
  rw [sat_partition_map]
  exact PartitionVectors.payload (SatSubsetSum.output p)

end NPFormal.NumericRoutes
