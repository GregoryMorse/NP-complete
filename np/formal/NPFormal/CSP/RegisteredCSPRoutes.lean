import NPFormal.CSP.TableTyping
import NPFormal.Hamiltonian.TypedGraphRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RegisteredCSPRoutes
open ReductionRoute NumericRoutes TypedGraphRoutes

def r_C10_sat_binary_csp : Route satProblem CSPCNF.binaryProblem :=
  .cons (TableTyping.satToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _))

theorem r_C10_sat_binary_csp_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_binary_csp input).prod=1 := rfl

def r_C10_sat_binary_csp_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_sat_binary_csp input)) :=
  exactWitnesses r_C10_sat_binary_csp input (r_C10_sat_binary_csp_factor input)

def r_C10_3sat_binary_csp : Route threeSatProblem CSPCNF.binaryProblem :=
  .cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _))

theorem r_C10_3sat_binary_csp_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_binary_csp input).prod=1 := rfl

def r_C10_3sat_binary_csp_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_3sat_binary_csp input)) :=
  exactWitnesses r_C10_3sat_binary_csp input (r_C10_3sat_binary_csp_factor input)

def r_C10_directed_hamiltonian_cycle_finite_csp : Route (cycleProblem true) CSPCNF.finiteProblem :=
  .cons (cycleThreeOf true).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _))

theorem r_C10_directed_hamiltonian_cycle_finite_csp_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_finite_csp input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_finite_csp_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_directed_hamiltonian_cycle_finite_csp input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_finite_csp input (r_C10_directed_hamiltonian_cycle_finite_csp_factor input)

def r_C10_directed_hamiltonian_cycle_binary_csp : Route (cycleProblem true) CSPCNF.binaryProblem :=
  .cons (cycleThreeOf true).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_binary_csp_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_binary_csp input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_binary_csp_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_directed_hamiltonian_cycle_binary_csp input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_binary_csp input (r_C10_directed_hamiltonian_cycle_binary_csp_factor input)

def r_C10_undirected_hamiltonian_cycle_finite_csp : Route (cycleProblem false) CSPCNF.finiteProblem :=
  .cons (cycleThreeOf false).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _))

theorem r_C10_undirected_hamiltonian_cycle_finite_csp_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_finite_csp input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_finite_csp_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_undirected_hamiltonian_cycle_finite_csp input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_finite_csp input (r_C10_undirected_hamiltonian_cycle_finite_csp_factor input)

def r_C10_undirected_hamiltonian_cycle_binary_csp : Route (cycleProblem false) CSPCNF.binaryProblem :=
  .cons (cycleThreeOf false).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_binary_csp_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_binary_csp input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_binary_csp_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_undirected_hamiltonian_cycle_binary_csp input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_binary_csp input (r_C10_undirected_hamiltonian_cycle_binary_csp_factor input)

def r_C10_binary_ilp_finite_csp : Route BinaryILP.problem CSPCNF.finiteProblem :=
  .cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _))

theorem r_C10_binary_ilp_finite_csp_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_finite_csp input).prod=1 := rfl

def r_C10_binary_ilp_finite_csp_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_binary_ilp_finite_csp input)) :=
  exactWitnesses r_C10_binary_ilp_finite_csp input (r_C10_binary_ilp_finite_csp_factor input)

def r_C10_binary_ilp_binary_csp : Route BinaryILP.problem CSPCNF.binaryProblem :=
  .cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _)))

theorem r_C10_binary_ilp_binary_csp_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_binary_csp input).prod=1 := rfl

def r_C10_binary_ilp_binary_csp_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_binary_ilp_binary_csp input)) :=
  exactWitnesses r_C10_binary_ilp_binary_csp input (r_C10_binary_ilp_binary_csp_factor input)

def r_C10_subset_sum_finite_csp : Route NumericILP.sumProblem CSPCNF.finiteProblem :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _)))

theorem r_C10_subset_sum_finite_csp_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_finite_csp input).prod=1 := rfl

def r_C10_subset_sum_finite_csp_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_subset_sum_finite_csp input)) :=
  exactWitnesses r_C10_subset_sum_finite_csp input (r_C10_subset_sum_finite_csp_factor input)

def r_C10_subset_sum_binary_csp : Route NumericILP.sumProblem CSPCNF.binaryProblem :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _))))

theorem r_C10_subset_sum_binary_csp_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_binary_csp input).prod=1 := rfl

def r_C10_subset_sum_binary_csp_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_subset_sum_binary_csp input)) :=
  exactWitnesses r_C10_subset_sum_binary_csp input (r_C10_subset_sum_binary_csp_factor input)

def r_C10_knapsack_finite_csp : Route NumericILP.knapsackProblem CSPCNF.finiteProblem :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _)))

theorem r_C10_knapsack_finite_csp_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_finite_csp input).prod=1 := rfl

def r_C10_knapsack_finite_csp_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_knapsack_finite_csp input)) :=
  exactWitnesses r_C10_knapsack_finite_csp input (r_C10_knapsack_finite_csp_factor input)

def r_C10_knapsack_binary_csp : Route NumericILP.knapsackProblem CSPCNF.binaryProblem :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _))))

theorem r_C10_knapsack_binary_csp_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_binary_csp input).prod=1 := rfl

def r_C10_knapsack_binary_csp_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_knapsack_binary_csp input)) :=
  exactWitnesses r_C10_knapsack_binary_csp input (r_C10_knapsack_binary_csp_factor input)

def r_C10_partition_finite_csp : Route PartitionSum.problem CSPCNF.finiteProblem :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _))))

theorem r_C10_partition_finite_csp_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_finite_csp input).prod=1 := rfl

def r_C10_partition_finite_csp_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_partition_finite_csp input)) :=
  exactWitnesses r_C10_partition_finite_csp input (r_C10_partition_finite_csp_factor input)

def r_C10_partition_binary_csp : Route PartitionSum.problem CSPCNF.binaryProblem :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _)))))

theorem r_C10_partition_binary_csp_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_binary_csp input).prod=1 := rfl

def r_C10_partition_binary_csp_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_partition_binary_csp input)) :=
  exactWitnesses r_C10_partition_binary_csp input (r_C10_partition_binary_csp_factor input)

def r_C10_finite_csp_subset_sum : Route CSPCNF.finiteProblem NumericILP.sumProblem :=
  .cons (CSPCNF.finite3SAT).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_finite_csp_subset_sum_factor (input : (CSPCNF.finiteProblem).Instance) :
    (factorTrace r_C10_finite_csp_subset_sum input).prod=1 := rfl

def r_C10_finite_csp_subset_sum_witnesses (input : (CSPCNF.finiteProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.finiteProblem input) (Solutions NumericILP.sumProblem (evaluate r_C10_finite_csp_subset_sum input)) :=
  exactWitnesses r_C10_finite_csp_subset_sum input (r_C10_finite_csp_subset_sum_factor input)

def r_C10_finite_csp_knapsack : Route CSPCNF.finiteProblem NumericILP.knapsackProblem :=
  .cons (CSPCNF.finite3SAT).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_finite_csp_knapsack_factor (input : (CSPCNF.finiteProblem).Instance) :
    (factorTrace r_C10_finite_csp_knapsack input).prod=1 := rfl

def r_C10_finite_csp_knapsack_witnesses (input : (CSPCNF.finiteProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.finiteProblem input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_finite_csp_knapsack input)) :=
  exactWitnesses r_C10_finite_csp_knapsack input (r_C10_finite_csp_knapsack_factor input)

def r_C10_finite_csp_partition : Route CSPCNF.finiteProblem PartitionSum.problem :=
  .cons (CSPCNF.finite3SAT).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_finite_csp_partition_factor (input : (CSPCNF.finiteProblem).Instance) :
    (factorTrace r_C10_finite_csp_partition input).prod=1 := rfl

def r_C10_finite_csp_partition_witnesses (input : (CSPCNF.finiteProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.finiteProblem input) (Solutions PartitionSum.problem (evaluate r_C10_finite_csp_partition input)) :=
  exactWitnesses r_C10_finite_csp_partition input (r_C10_finite_csp_partition_factor input)

def r_C10_binary_csp_subset_sum : Route CSPCNF.binaryProblem NumericILP.sumProblem :=
  .cons (CSPCNF.binary3SAT).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_binary_csp_subset_sum_factor (input : (CSPCNF.binaryProblem).Instance) :
    (factorTrace r_C10_binary_csp_subset_sum input).prod=1 := rfl

def r_C10_binary_csp_subset_sum_witnesses (input : (CSPCNF.binaryProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.binaryProblem input) (Solutions NumericILP.sumProblem (evaluate r_C10_binary_csp_subset_sum input)) :=
  exactWitnesses r_C10_binary_csp_subset_sum input (r_C10_binary_csp_subset_sum_factor input)

def r_C10_binary_csp_knapsack : Route CSPCNF.binaryProblem NumericILP.knapsackProblem :=
  .cons (CSPCNF.binary3SAT).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_binary_csp_knapsack_factor (input : (CSPCNF.binaryProblem).Instance) :
    (factorTrace r_C10_binary_csp_knapsack input).prod=1 := rfl

def r_C10_binary_csp_knapsack_witnesses (input : (CSPCNF.binaryProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.binaryProblem input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_binary_csp_knapsack input)) :=
  exactWitnesses r_C10_binary_csp_knapsack input (r_C10_binary_csp_knapsack_factor input)

def r_C10_binary_csp_partition : Route CSPCNF.binaryProblem PartitionSum.problem :=
  .cons (CSPCNF.binary3SAT).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_binary_csp_partition_factor (input : (CSPCNF.binaryProblem).Instance) :
    (factorTrace r_C10_binary_csp_partition input).prod=1 := rfl

def r_C10_binary_csp_partition_witnesses (input : (CSPCNF.binaryProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.binaryProblem input) (Solutions PartitionSum.problem (evaluate r_C10_binary_csp_partition input)) :=
  exactWitnesses r_C10_binary_csp_partition input (r_C10_binary_csp_partition_factor input)

end NPFormal.RegisteredCSPRoutes
