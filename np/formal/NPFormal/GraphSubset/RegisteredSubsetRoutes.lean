import NPFormal.CSP.TableTyping
import NPFormal.Hamiltonian.TypedGraphRoutes
import NPFormal.GraphSubset.ResolvedSubsetCardinality
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RegisteredSubsetRoutes
open ReductionRoute NumericRoutes TypedGraphRoutes

def r_C10_vertex_cover_subset_sum : Route (SubsetDuality.problem .cover) NumericILP.sumProblem :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_vertex_cover_subset_sum_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_subset_sum input).prod=1 := rfl

def r_C10_vertex_cover_subset_sum_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions NumericILP.sumProblem (evaluate r_C10_vertex_cover_subset_sum input)) :=
  exactWitnesses r_C10_vertex_cover_subset_sum input (r_C10_vertex_cover_subset_sum_factor input)

def r_C10_vertex_cover_knapsack : Route (SubsetDuality.problem .cover) NumericILP.knapsackProblem :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_vertex_cover_knapsack_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_knapsack input).prod=1 := rfl

def r_C10_vertex_cover_knapsack_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_vertex_cover_knapsack input)) :=
  exactWitnesses r_C10_vertex_cover_knapsack input (r_C10_vertex_cover_knapsack_factor input)

def r_C10_vertex_cover_partition : Route (SubsetDuality.problem .cover) PartitionSum.problem :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_vertex_cover_partition_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_partition input).prod=1 := rfl

def r_C10_vertex_cover_partition_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions PartitionSum.problem (evaluate r_C10_vertex_cover_partition input)) :=
  exactWitnesses r_C10_vertex_cover_partition input (r_C10_vertex_cover_partition_factor input)

def r_C10_vertex_cover_finite_csp : Route (SubsetDuality.problem .cover) CSPCNF.finiteProblem :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _))

theorem r_C10_vertex_cover_finite_csp_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_finite_csp input).prod=1 := rfl

def r_C10_vertex_cover_finite_csp_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_vertex_cover_finite_csp input)) :=
  exactWitnesses r_C10_vertex_cover_finite_csp input (r_C10_vertex_cover_finite_csp_factor input)

def r_C10_vertex_cover_binary_csp : Route (SubsetDuality.problem .cover) CSPCNF.binaryProblem :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _)))

theorem r_C10_vertex_cover_binary_csp_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_binary_csp input).prod=1 := rfl

def r_C10_vertex_cover_binary_csp_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_vertex_cover_binary_csp input)) :=
  exactWitnesses r_C10_vertex_cover_binary_csp input (r_C10_vertex_cover_binary_csp_factor input)

def r_C10_independent_set_subset_sum : Route (SubsetDuality.problem .independent) NumericILP.sumProblem :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_independent_set_subset_sum_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_subset_sum input).prod=1 := rfl

def r_C10_independent_set_subset_sum_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions NumericILP.sumProblem (evaluate r_C10_independent_set_subset_sum input)) :=
  exactWitnesses r_C10_independent_set_subset_sum input (r_C10_independent_set_subset_sum_factor input)

def r_C10_independent_set_knapsack : Route (SubsetDuality.problem .independent) NumericILP.knapsackProblem :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_independent_set_knapsack_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_knapsack input).prod=1 := rfl

def r_C10_independent_set_knapsack_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_independent_set_knapsack input)) :=
  exactWitnesses r_C10_independent_set_knapsack input (r_C10_independent_set_knapsack_factor input)

def r_C10_independent_set_partition : Route (SubsetDuality.problem .independent) PartitionSum.problem :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_independent_set_partition_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_partition input).prod=1 := rfl

def r_C10_independent_set_partition_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions PartitionSum.problem (evaluate r_C10_independent_set_partition input)) :=
  exactWitnesses r_C10_independent_set_partition input (r_C10_independent_set_partition_factor input)

def r_C10_independent_set_finite_csp : Route (SubsetDuality.problem .independent) CSPCNF.finiteProblem :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _))

theorem r_C10_independent_set_finite_csp_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_finite_csp input).prod=1 := rfl

def r_C10_independent_set_finite_csp_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_independent_set_finite_csp input)) :=
  exactWitnesses r_C10_independent_set_finite_csp input (r_C10_independent_set_finite_csp_factor input)

def r_C10_independent_set_binary_csp : Route (SubsetDuality.problem .independent) CSPCNF.binaryProblem :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _)))

theorem r_C10_independent_set_binary_csp_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_binary_csp input).prod=1 := rfl

def r_C10_independent_set_binary_csp_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_independent_set_binary_csp input)) :=
  exactWitnesses r_C10_independent_set_binary_csp input (r_C10_independent_set_binary_csp_factor input)

def r_C10_clique_subset_sum : Route (SubsetDuality.problem .clique) NumericILP.sumProblem :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_clique_subset_sum_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_subset_sum input).prod=1 := rfl

def r_C10_clique_subset_sum_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions NumericILP.sumProblem (evaluate r_C10_clique_subset_sum input)) :=
  exactWitnesses r_C10_clique_subset_sum input (r_C10_clique_subset_sum_factor input)

def r_C10_clique_knapsack : Route (SubsetDuality.problem .clique) NumericILP.knapsackProblem :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_clique_knapsack_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_knapsack input).prod=1 := rfl

def r_C10_clique_knapsack_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_clique_knapsack input)) :=
  exactWitnesses r_C10_clique_knapsack input (r_C10_clique_knapsack_factor input)

def r_C10_clique_partition : Route (SubsetDuality.problem .clique) PartitionSum.problem :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_clique_partition_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_partition input).prod=1 := rfl

def r_C10_clique_partition_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions PartitionSum.problem (evaluate r_C10_clique_partition input)) :=
  exactWitnesses r_C10_clique_partition input (r_C10_clique_partition_factor input)

def r_C10_clique_finite_csp : Route (SubsetDuality.problem .clique) CSPCNF.finiteProblem :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _))

theorem r_C10_clique_finite_csp_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_finite_csp input).prod=1 := rfl

def r_C10_clique_finite_csp_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_clique_finite_csp input)) :=
  exactWitnesses r_C10_clique_finite_csp input (r_C10_clique_finite_csp_factor input)

def r_C10_clique_binary_csp : Route (SubsetDuality.problem .clique) CSPCNF.binaryProblem :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _)))

theorem r_C10_clique_binary_csp_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_binary_csp input).prod=1 := rfl

def r_C10_clique_binary_csp_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_clique_binary_csp input)) :=
  exactWitnesses r_C10_clique_binary_csp input (r_C10_clique_binary_csp_factor input)

end NPFormal.RegisteredSubsetRoutes
