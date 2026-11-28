import NPFormal.Numeric.NumericRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RegisteredNumericRoutes
open ReductionRoute NumericRoutes

def r_C10_sat_knapsack : Route satProblem NumericILP.knapsackProblem :=
  .cons (SatSubsetSum.reduction).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _))

theorem r_C10_sat_knapsack_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_knapsack input).prod=1 := rfl

def r_C10_sat_knapsack_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_sat_knapsack input)) :=
  exactWitnesses r_C10_sat_knapsack input (r_C10_sat_knapsack_factor input)

def r_C10_sat_partition : Route satProblem PartitionSum.problem :=
  .cons (SatSubsetSum.reduction).toUniform (.cons (PartitionPolicy.reduction).toUniform (.identity _))

theorem r_C10_sat_partition_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_partition input).prod=1 := rfl

def r_C10_sat_partition_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions PartitionSum.problem (evaluate r_C10_sat_partition input)) :=
  exactWitnesses r_C10_sat_partition input (r_C10_sat_partition_factor input)

def r_C10_3sat_knapsack : Route threeSatProblem NumericILP.knapsackProblem :=
  .cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _))

theorem r_C10_3sat_knapsack_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_knapsack input).prod=1 := rfl

def r_C10_3sat_knapsack_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_3sat_knapsack input)) :=
  exactWitnesses r_C10_3sat_knapsack input (r_C10_3sat_knapsack_factor input)

def r_C10_3sat_partition : Route threeSatProblem PartitionSum.problem :=
  .cons (threeSatToSum).toUniform (.cons (PartitionPolicy.reduction).toUniform (.identity _))

theorem r_C10_3sat_partition_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_partition input).prod=1 := rfl

def r_C10_3sat_partition_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions PartitionSum.problem (evaluate r_C10_3sat_partition input)) :=
  exactWitnesses r_C10_3sat_partition input (r_C10_3sat_partition_factor input)

def r_C10_binary_ilp_subset_sum : Route BinaryILP.problem NumericILP.sumProblem :=
  .cons (ilpToThreeSat).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_binary_ilp_subset_sum_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_subset_sum input).prod=1 := rfl

def r_C10_binary_ilp_subset_sum_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions NumericILP.sumProblem (evaluate r_C10_binary_ilp_subset_sum input)) :=
  exactWitnesses r_C10_binary_ilp_subset_sum input (r_C10_binary_ilp_subset_sum_factor input)

def r_C10_binary_ilp_knapsack : Route BinaryILP.problem NumericILP.knapsackProblem :=
  .cons (ilpToThreeSat).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_binary_ilp_knapsack_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_knapsack input).prod=1 := rfl

def r_C10_binary_ilp_knapsack_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_binary_ilp_knapsack input)) :=
  exactWitnesses r_C10_binary_ilp_knapsack input (r_C10_binary_ilp_knapsack_factor input)

def r_C10_binary_ilp_partition : Route BinaryILP.problem PartitionSum.problem :=
  .cons (ilpToThreeSat).toUniform (.cons (threeSatToSum).toUniform (.cons (PartitionPolicy.reduction).toUniform (.identity _)))

theorem r_C10_binary_ilp_partition_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_partition input).prod=1 := rfl

def r_C10_binary_ilp_partition_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions PartitionSum.problem (evaluate r_C10_binary_ilp_partition input)) :=
  exactWitnesses r_C10_binary_ilp_partition input (r_C10_binary_ilp_partition_factor input)

def r_C10_subset_sum_sat : Route NumericILP.sumProblem satProblem :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ModularILP.reduction false).toUniform (.identity _))

theorem r_C10_subset_sum_sat_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_sat input).prod=1 := rfl

def r_C10_subset_sum_sat_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions satProblem (evaluate r_C10_subset_sum_sat input)) :=
  exactWitnesses r_C10_subset_sum_sat input (r_C10_subset_sum_sat_factor input)

def r_C10_subset_sum_3sat : Route NumericILP.sumProblem threeSatProblem :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.identity _))

theorem r_C10_subset_sum_3sat_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_3sat input).prod=1 := rfl

def r_C10_subset_sum_3sat_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions threeSatProblem (evaluate r_C10_subset_sum_3sat input)) :=
  exactWitnesses r_C10_subset_sum_3sat input (r_C10_subset_sum_3sat_factor input)

def r_C10_knapsack_sat : Route NumericILP.knapsackProblem satProblem :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ModularILP.reduction false).toUniform (.identity _))

theorem r_C10_knapsack_sat_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_sat input).prod=1 := rfl

def r_C10_knapsack_sat_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions satProblem (evaluate r_C10_knapsack_sat input)) :=
  exactWitnesses r_C10_knapsack_sat input (r_C10_knapsack_sat_factor input)

def r_C10_knapsack_3sat : Route NumericILP.knapsackProblem threeSatProblem :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.identity _))

theorem r_C10_knapsack_3sat_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_3sat input).prod=1 := rfl

def r_C10_knapsack_3sat_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions threeSatProblem (evaluate r_C10_knapsack_3sat input)) :=
  exactWitnesses r_C10_knapsack_3sat input (r_C10_knapsack_3sat_factor input)

def r_C10_knapsack_subset_sum : Route NumericILP.knapsackProblem NumericILP.sumProblem :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (threeSatToSum).toUniform (.identity _)))

theorem r_C10_knapsack_subset_sum_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_subset_sum input).prod=1 := rfl

def r_C10_knapsack_subset_sum_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions NumericILP.sumProblem (evaluate r_C10_knapsack_subset_sum input)) :=
  exactWitnesses r_C10_knapsack_subset_sum input (r_C10_knapsack_subset_sum_factor input)

def r_C10_knapsack_partition : Route NumericILP.knapsackProblem PartitionSum.problem :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (threeSatToSum).toUniform (.cons (PartitionPolicy.reduction).toUniform (.identity _))))

theorem r_C10_knapsack_partition_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_partition input).prod=1 := rfl

def r_C10_knapsack_partition_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions PartitionSum.problem (evaluate r_C10_knapsack_partition input)) :=
  exactWitnesses r_C10_knapsack_partition input (r_C10_knapsack_partition_factor input)

def r_C10_partition_sat : Route PartitionSum.problem satProblem :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ModularILP.reduction false).toUniform (.identity _)))

theorem r_C10_partition_sat_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_sat input).prod=1 := rfl

def r_C10_partition_sat_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions satProblem (evaluate r_C10_partition_sat input)) :=
  exactWitnesses r_C10_partition_sat input (r_C10_partition_sat_factor input)

def r_C10_partition_3sat : Route PartitionSum.problem threeSatProblem :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.identity _)))

theorem r_C10_partition_3sat_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_3sat input).prod=1 := rfl

def r_C10_partition_3sat_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions threeSatProblem (evaluate r_C10_partition_3sat input)) :=
  exactWitnesses r_C10_partition_3sat input (r_C10_partition_3sat_factor input)

def r_C10_partition_binary_ilp : Route PartitionSum.problem BinaryILP.problem :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.identity _))

theorem r_C10_partition_binary_ilp_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_binary_ilp input).prod=1 := rfl

def r_C10_partition_binary_ilp_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions BinaryILP.problem (evaluate r_C10_partition_binary_ilp input)) :=
  exactWitnesses r_C10_partition_binary_ilp input (r_C10_partition_binary_ilp_factor input)

def r_C10_partition_knapsack : Route PartitionSum.problem NumericILP.knapsackProblem :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _))

theorem r_C10_partition_knapsack_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_knapsack input).prod=1 := rfl

def r_C10_partition_knapsack_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_partition_knapsack input)) :=
  exactWitnesses r_C10_partition_knapsack input (r_C10_partition_knapsack_factor input)

end NPFormal.RegisteredNumericRoutes
