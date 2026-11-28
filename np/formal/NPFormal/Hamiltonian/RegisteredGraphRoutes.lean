import NPFormal.Hamiltonian.TypedGraphRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RegisteredGraphRoutes
open ReductionRoute NumericRoutes TypedGraphRoutes

def r_C10_directed_hamiltonian_cycle_subset_sum : Route (cycleProblem true) NumericILP.sumProblem :=
  .cons (cycleThreeOf true).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_directed_hamiltonian_cycle_subset_sum_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_subset_sum input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_subset_sum_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions NumericILP.sumProblem (evaluate r_C10_directed_hamiltonian_cycle_subset_sum input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_subset_sum input (r_C10_directed_hamiltonian_cycle_subset_sum_factor input)

def r_C10_directed_hamiltonian_cycle_knapsack : Route (cycleProblem true) NumericILP.knapsackProblem :=
  .cons (cycleThreeOf true).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_knapsack_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_knapsack input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_knapsack_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_directed_hamiltonian_cycle_knapsack input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_knapsack input (r_C10_directed_hamiltonian_cycle_knapsack_factor input)

def r_C10_directed_hamiltonian_cycle_partition : Route (cycleProblem true) PartitionSum.problem :=
  .cons (cycleThreeOf true).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_partition_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_partition input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_partition_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions PartitionSum.problem (evaluate r_C10_directed_hamiltonian_cycle_partition input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_partition input (r_C10_directed_hamiltonian_cycle_partition_factor input)

def r_C10_undirected_hamiltonian_cycle_subset_sum : Route (cycleProblem false) NumericILP.sumProblem :=
  .cons (cycleThreeOf false).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_undirected_hamiltonian_cycle_subset_sum_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_subset_sum input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_subset_sum_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions NumericILP.sumProblem (evaluate r_C10_undirected_hamiltonian_cycle_subset_sum input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_subset_sum input (r_C10_undirected_hamiltonian_cycle_subset_sum_factor input)

def r_C10_undirected_hamiltonian_cycle_knapsack : Route (cycleProblem false) NumericILP.knapsackProblem :=
  .cons (cycleThreeOf false).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_knapsack_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_knapsack input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_knapsack_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_undirected_hamiltonian_cycle_knapsack input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_knapsack input (r_C10_undirected_hamiltonian_cycle_knapsack_factor input)

def r_C10_undirected_hamiltonian_cycle_partition : Route (cycleProblem false) PartitionSum.problem :=
  .cons (cycleThreeOf false).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_partition_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_partition input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_partition_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions PartitionSum.problem (evaluate r_C10_undirected_hamiltonian_cycle_partition input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_partition input (r_C10_undirected_hamiltonian_cycle_partition_factor input)

end NPFormal.RegisteredGraphRoutes
