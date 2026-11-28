import NPFormal.GraphSubset.RegisteredSubsetDestinations
import NPFormal.ExactCover.TableExactCover
import NPFormal.ExactCover.SparseCover
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RegisteredExactCoverRoutes
open ReductionRoute NumericRoutes TypedGraphRoutes

def r_C10_sat_exact_cover : Route satProblem IndexedExactCover.problem :=
  .cons (TypedCNF.exactPrefix).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_sat_exact_cover_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_exact_cover input).prod=1 := rfl

def r_C10_sat_exact_cover_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions IndexedExactCover.problem (evaluate r_C10_sat_exact_cover input)) :=
  exactWitnesses r_C10_sat_exact_cover input (r_C10_sat_exact_cover_factor input)

def r_C10_directed_hamiltonian_cycle_exact_cover : Route (cycleProblem true) IndexedExactCover.problem :=
  .cons (cycleThreeOf true).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_directed_hamiltonian_cycle_exact_cover_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_exact_cover input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_exact_cover_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions IndexedExactCover.problem (evaluate r_C10_directed_hamiltonian_cycle_exact_cover input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_exact_cover input (r_C10_directed_hamiltonian_cycle_exact_cover_factor input)

def r_C10_undirected_hamiltonian_cycle_exact_cover : Route (cycleProblem false) IndexedExactCover.problem :=
  .cons (cycleThreeOf false).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_undirected_hamiltonian_cycle_exact_cover_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_exact_cover input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_exact_cover_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions IndexedExactCover.problem (evaluate r_C10_undirected_hamiltonian_cycle_exact_cover input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_exact_cover input (r_C10_undirected_hamiltonian_cycle_exact_cover_factor input)

def r_C10_binary_ilp_exact_cover : Route BinaryILP.problem IndexedExactCover.problem :=
  .cons (ilpToThreeSat).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_binary_ilp_exact_cover_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_exact_cover input).prod=1 := rfl

def r_C10_binary_ilp_exact_cover_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions IndexedExactCover.problem (evaluate r_C10_binary_ilp_exact_cover input)) :=
  exactWitnesses r_C10_binary_ilp_exact_cover input (r_C10_binary_ilp_exact_cover_factor input)

def r_C10_vertex_cover_exact_cover : Route (SubsetDuality.problem .cover) IndexedExactCover.problem :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_vertex_cover_exact_cover_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_exact_cover input).prod=1 := rfl

def r_C10_vertex_cover_exact_cover_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions IndexedExactCover.problem (evaluate r_C10_vertex_cover_exact_cover input)) :=
  exactWitnesses r_C10_vertex_cover_exact_cover input (r_C10_vertex_cover_exact_cover_factor input)

def r_C10_independent_set_exact_cover : Route (SubsetDuality.problem .independent) IndexedExactCover.problem :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_independent_set_exact_cover_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_exact_cover input).prod=1 := rfl

def r_C10_independent_set_exact_cover_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions IndexedExactCover.problem (evaluate r_C10_independent_set_exact_cover input)) :=
  exactWitnesses r_C10_independent_set_exact_cover input (r_C10_independent_set_exact_cover_factor input)

def r_C10_clique_exact_cover : Route (SubsetDuality.problem .clique) IndexedExactCover.problem :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_clique_exact_cover_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_exact_cover input).prod=1 := rfl

def r_C10_clique_exact_cover_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions IndexedExactCover.problem (evaluate r_C10_clique_exact_cover input)) :=
  exactWitnesses r_C10_clique_exact_cover input (r_C10_clique_exact_cover_factor input)

def r_C10_exact_cover_vertex_cover : Route IndexedExactCover.problem (SubsetDuality.problem .cover) :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_exact_cover_vertex_cover_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_vertex_cover input).prod=1 := rfl

def r_C10_exact_cover_vertex_cover_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_exact_cover_vertex_cover input)) :=
  exactWitnesses r_C10_exact_cover_vertex_cover input (r_C10_exact_cover_vertex_cover_factor input)

def r_C10_exact_cover_independent_set : Route IndexedExactCover.problem (SubsetDuality.problem .independent) :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_exact_cover_independent_set_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_independent_set input).prod=1 := rfl

def r_C10_exact_cover_independent_set_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_exact_cover_independent_set input)) :=
  exactWitnesses r_C10_exact_cover_independent_set input (r_C10_exact_cover_independent_set_factor input)

def r_C10_exact_cover_clique : Route IndexedExactCover.problem (SubsetDuality.problem .clique) :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_exact_cover_clique_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_clique input).prod=1 := rfl

def r_C10_exact_cover_clique_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_exact_cover_clique input)) :=
  exactWitnesses r_C10_exact_cover_clique input (r_C10_exact_cover_clique_factor input)

def r_C10_exact_cover_subset_sum : Route IndexedExactCover.problem NumericILP.sumProblem :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_exact_cover_subset_sum_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_subset_sum input).prod=1 := rfl

def r_C10_exact_cover_subset_sum_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions NumericILP.sumProblem (evaluate r_C10_exact_cover_subset_sum input)) :=
  exactWitnesses r_C10_exact_cover_subset_sum input (r_C10_exact_cover_subset_sum_factor input)

def r_C10_exact_cover_knapsack : Route IndexedExactCover.problem NumericILP.knapsackProblem :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_exact_cover_knapsack_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_knapsack input).prod=1 := rfl

def r_C10_exact_cover_knapsack_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_exact_cover_knapsack input)) :=
  exactWitnesses r_C10_exact_cover_knapsack input (r_C10_exact_cover_knapsack_factor input)

def r_C10_exact_cover_partition : Route IndexedExactCover.problem PartitionSum.problem :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_exact_cover_partition_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_partition input).prod=1 := rfl

def r_C10_exact_cover_partition_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions PartitionSum.problem (evaluate r_C10_exact_cover_partition input)) :=
  exactWitnesses r_C10_exact_cover_partition input (r_C10_exact_cover_partition_factor input)

def r_C10_exact_cover_set_packing : Route IndexedExactCover.problem SetPackingBridge.problem :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_exact_cover_set_packing_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_set_packing input).prod=1 := rfl

def r_C10_exact_cover_set_packing_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions SetPackingBridge.problem (evaluate r_C10_exact_cover_set_packing input)) :=
  exactWitnesses r_C10_exact_cover_set_packing input (r_C10_exact_cover_set_packing_factor input)

def r_C10_exact_cover_finite_csp : Route IndexedExactCover.problem CSPCNF.finiteProblem :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _))

theorem r_C10_exact_cover_finite_csp_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_finite_csp input).prod=1 := rfl

def r_C10_exact_cover_finite_csp_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_exact_cover_finite_csp input)) :=
  exactWitnesses r_C10_exact_cover_finite_csp input (r_C10_exact_cover_finite_csp_factor input)

def r_C10_exact_cover_binary_csp : Route IndexedExactCover.problem CSPCNF.binaryProblem :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _)))

theorem r_C10_exact_cover_binary_csp_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_binary_csp input).prod=1 := rfl

def r_C10_exact_cover_binary_csp_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_exact_cover_binary_csp input)) :=
  exactWitnesses r_C10_exact_cover_binary_csp input (r_C10_exact_cover_binary_csp_factor input)

def r_C10_exact_cover_graph_homomorphism : Route IndexedExactCover.problem (GraphMapData.problem .homomorphism) :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _)))

theorem r_C10_exact_cover_graph_homomorphism_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_graph_homomorphism input).prod=1 := rfl

def r_C10_exact_cover_graph_homomorphism_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_exact_cover_graph_homomorphism input)) :=
  exactWitnesses r_C10_exact_cover_graph_homomorphism input (r_C10_exact_cover_graph_homomorphism_factor input)

def r_C10_exact_cover_subgraph_isomorphism : Route IndexedExactCover.problem (GraphMapData.problem .subgraph) :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _)))

theorem r_C10_exact_cover_subgraph_isomorphism_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_subgraph_isomorphism input).prod=1 := rfl

def r_C10_exact_cover_subgraph_isomorphism_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_exact_cover_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_exact_cover_subgraph_isomorphism input (r_C10_exact_cover_subgraph_isomorphism_factor input)

def r_C10_exact_cover_induced_subgraph_isomorphism : Route IndexedExactCover.problem (GraphMapData.problem .induced) :=
  .cons (SparseCover.indexedThree .auto).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _)))

theorem r_C10_exact_cover_induced_subgraph_isomorphism_factor (input : (IndexedExactCover.problem).Instance) :
    (factorTrace r_C10_exact_cover_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_exact_cover_induced_subgraph_isomorphism_witnesses (input : (IndexedExactCover.problem).Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_exact_cover_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_exact_cover_induced_subgraph_isomorphism input (r_C10_exact_cover_induced_subgraph_isomorphism_factor input)

def r_C10_subset_sum_exact_cover : Route NumericILP.sumProblem IndexedExactCover.problem :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _)))

theorem r_C10_subset_sum_exact_cover_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_exact_cover input).prod=1 := rfl

def r_C10_subset_sum_exact_cover_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions IndexedExactCover.problem (evaluate r_C10_subset_sum_exact_cover input)) :=
  exactWitnesses r_C10_subset_sum_exact_cover input (r_C10_subset_sum_exact_cover_factor input)

def r_C10_knapsack_exact_cover : Route NumericILP.knapsackProblem IndexedExactCover.problem :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _)))

theorem r_C10_knapsack_exact_cover_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_exact_cover input).prod=1 := rfl

def r_C10_knapsack_exact_cover_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions IndexedExactCover.problem (evaluate r_C10_knapsack_exact_cover input)) :=
  exactWitnesses r_C10_knapsack_exact_cover input (r_C10_knapsack_exact_cover_factor input)

def r_C10_partition_exact_cover : Route PartitionSum.problem IndexedExactCover.problem :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))))

theorem r_C10_partition_exact_cover_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_exact_cover input).prod=1 := rfl

def r_C10_partition_exact_cover_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions IndexedExactCover.problem (evaluate r_C10_partition_exact_cover input)) :=
  exactWitnesses r_C10_partition_exact_cover input (r_C10_partition_exact_cover_factor input)

def r_C10_set_packing_exact_cover : Route SetPackingBridge.problem IndexedExactCover.problem :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _)))

theorem r_C10_set_packing_exact_cover_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_exact_cover input).prod=1 := rfl

def r_C10_set_packing_exact_cover_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions IndexedExactCover.problem (evaluate r_C10_set_packing_exact_cover input)) :=
  exactWitnesses r_C10_set_packing_exact_cover input (r_C10_set_packing_exact_cover_factor input)

def r_C10_finite_csp_exact_cover : Route CSPCNF.finiteProblem IndexedExactCover.problem :=
  .cons (CSPCNF.finite3SAT).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_finite_csp_exact_cover_factor (input : (CSPCNF.finiteProblem).Instance) :
    (factorTrace r_C10_finite_csp_exact_cover input).prod=1 := rfl

def r_C10_finite_csp_exact_cover_witnesses (input : (CSPCNF.finiteProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.finiteProblem input) (Solutions IndexedExactCover.problem (evaluate r_C10_finite_csp_exact_cover input)) :=
  exactWitnesses r_C10_finite_csp_exact_cover input (r_C10_finite_csp_exact_cover_factor input)

def r_C10_binary_csp_exact_cover : Route CSPCNF.binaryProblem IndexedExactCover.problem :=
  .cons (CSPCNF.binary3SAT).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_binary_csp_exact_cover_factor (input : (CSPCNF.binaryProblem).Instance) :
    (factorTrace r_C10_binary_csp_exact_cover input).prod=1 := rfl

def r_C10_binary_csp_exact_cover_witnesses (input : (CSPCNF.binaryProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.binaryProblem input) (Solutions IndexedExactCover.problem (evaluate r_C10_binary_csp_exact_cover input)) :=
  exactWitnesses r_C10_binary_csp_exact_cover input (r_C10_binary_csp_exact_cover_factor input)

def r_C10_graph_homomorphism_exact_cover : Route (GraphMapData.problem .homomorphism) IndexedExactCover.problem :=
  .cons (BinaryPlanCompiler.three false .homomorphism).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_graph_homomorphism_exact_cover_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_exact_cover input).prod=1 := rfl

def r_C10_graph_homomorphism_exact_cover_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions IndexedExactCover.problem (evaluate r_C10_graph_homomorphism_exact_cover input)) :=
  exactWitnesses r_C10_graph_homomorphism_exact_cover input (r_C10_graph_homomorphism_exact_cover_factor input)

def r_C10_subgraph_isomorphism_exact_cover : Route (GraphMapData.problem .subgraph) IndexedExactCover.problem :=
  .cons (BinaryPlanCompiler.three false .subgraph).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_subgraph_isomorphism_exact_cover_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_exact_cover input).prod=1 := rfl

def r_C10_subgraph_isomorphism_exact_cover_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions IndexedExactCover.problem (evaluate r_C10_subgraph_isomorphism_exact_cover input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_exact_cover input (r_C10_subgraph_isomorphism_exact_cover_factor input)

def r_C10_induced_subgraph_isomorphism_exact_cover : Route (GraphMapData.problem .induced) IndexedExactCover.problem :=
  .cons (BinaryPlanCompiler.three false .induced).toUniform (.cons (SatExactCover.reduction).toUniform (.identity _))

theorem r_C10_induced_subgraph_isomorphism_exact_cover_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_exact_cover input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_exact_cover_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions IndexedExactCover.problem (evaluate r_C10_induced_subgraph_isomorphism_exact_cover input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_exact_cover input (r_C10_induced_subgraph_isomorphism_exact_cover_factor input)

end NPFormal.RegisteredExactCoverRoutes
