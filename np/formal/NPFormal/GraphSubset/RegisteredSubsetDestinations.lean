import NPFormal.GraphSubset.ResolvedSubsetCardinality
import NPFormal.Hamiltonian.TypedGraphRoutes
import NPFormal.GraphMap.GraphMapTables
import NPFormal.GraphMap.OrderedGraphMap
import NPFormal.GraphMap.BinaryPlanCompiler
import NPFormal.TypedCNF
import NPFormal.GraphSubset.SatIndependentSet
import NPFormal.GraphSubset.SetPackingBridge
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RegisteredSubsetDestinations
open ReductionRoute NumericRoutes TypedGraphRoutes

def r_C10_sat_vertex_cover : Route satProblem (SubsetDuality.problem .cover) :=
  .cons (TypedCNF.exactPrefix).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_sat_vertex_cover_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_vertex_cover input).prod=1 := rfl

def r_C10_sat_vertex_cover_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_sat_vertex_cover input)) :=
  exactWitnesses r_C10_sat_vertex_cover input (r_C10_sat_vertex_cover_factor input)

def r_C10_sat_independent_set : Route satProblem (SubsetDuality.problem .independent) :=
  .cons (TypedCNF.exactPrefix).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_sat_independent_set_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_independent_set input).prod=1 := rfl

def r_C10_sat_independent_set_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_sat_independent_set input)) :=
  exactWitnesses r_C10_sat_independent_set input (r_C10_sat_independent_set_factor input)

def r_C10_sat_clique : Route satProblem (SubsetDuality.problem .clique) :=
  .cons (TypedCNF.exactPrefix).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_sat_clique_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_clique input).prod=1 := rfl

def r_C10_sat_clique_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_sat_clique input)) :=
  exactWitnesses r_C10_sat_clique input (r_C10_sat_clique_factor input)

def r_C10_3sat_vertex_cover : Route threeSatProblem (SubsetDuality.problem .cover) :=
  .cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _))

theorem r_C10_3sat_vertex_cover_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_vertex_cover input).prod=1 := rfl

def r_C10_3sat_vertex_cover_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_3sat_vertex_cover input)) :=
  exactWitnesses r_C10_3sat_vertex_cover input (r_C10_3sat_vertex_cover_factor input)

def r_C10_3sat_clique : Route threeSatProblem (SubsetDuality.problem .clique) :=
  .cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _))

theorem r_C10_3sat_clique_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_clique input).prod=1 := rfl

def r_C10_3sat_clique_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_3sat_clique input)) :=
  exactWitnesses r_C10_3sat_clique input (r_C10_3sat_clique_factor input)

def r_C10_3sat_set_packing : Route threeSatProblem SetPackingBridge.problem :=
  .cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _))

theorem r_C10_3sat_set_packing_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_set_packing input).prod=1 := rfl

def r_C10_3sat_set_packing_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions SetPackingBridge.problem (evaluate r_C10_3sat_set_packing input)) :=
  exactWitnesses r_C10_3sat_set_packing input (r_C10_3sat_set_packing_factor input)

def r_C10_directed_hamiltonian_cycle_vertex_cover : Route (cycleProblem true) (SubsetDuality.problem .cover) :=
  .cons (cycleThreeOf true).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_vertex_cover_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_vertex_cover input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_vertex_cover_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_directed_hamiltonian_cycle_vertex_cover input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_vertex_cover input (r_C10_directed_hamiltonian_cycle_vertex_cover_factor input)

def r_C10_directed_hamiltonian_cycle_independent_set : Route (cycleProblem true) (SubsetDuality.problem .independent) :=
  .cons (cycleThreeOf true).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_directed_hamiltonian_cycle_independent_set_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_independent_set input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_independent_set_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_directed_hamiltonian_cycle_independent_set input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_independent_set input (r_C10_directed_hamiltonian_cycle_independent_set_factor input)

def r_C10_directed_hamiltonian_cycle_clique : Route (cycleProblem true) (SubsetDuality.problem .clique) :=
  .cons (cycleThreeOf true).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_clique_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_clique input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_clique_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_directed_hamiltonian_cycle_clique input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_clique input (r_C10_directed_hamiltonian_cycle_clique_factor input)

def r_C10_directed_hamiltonian_cycle_set_packing : Route (cycleProblem true) SetPackingBridge.problem :=
  .cons (cycleThreeOf true).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_set_packing_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_set_packing input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_set_packing_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions SetPackingBridge.problem (evaluate r_C10_directed_hamiltonian_cycle_set_packing input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_set_packing input (r_C10_directed_hamiltonian_cycle_set_packing_factor input)

def r_C10_undirected_hamiltonian_cycle_vertex_cover : Route (cycleProblem false) (SubsetDuality.problem .cover) :=
  .cons (cycleThreeOf false).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_vertex_cover_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_vertex_cover input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_vertex_cover_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_undirected_hamiltonian_cycle_vertex_cover input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_vertex_cover input (r_C10_undirected_hamiltonian_cycle_vertex_cover_factor input)

def r_C10_undirected_hamiltonian_cycle_independent_set : Route (cycleProblem false) (SubsetDuality.problem .independent) :=
  .cons (cycleThreeOf false).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_undirected_hamiltonian_cycle_independent_set_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_independent_set input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_independent_set_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_undirected_hamiltonian_cycle_independent_set input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_independent_set input (r_C10_undirected_hamiltonian_cycle_independent_set_factor input)

def r_C10_undirected_hamiltonian_cycle_clique : Route (cycleProblem false) (SubsetDuality.problem .clique) :=
  .cons (cycleThreeOf false).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_clique_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_clique input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_clique_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_undirected_hamiltonian_cycle_clique input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_clique input (r_C10_undirected_hamiltonian_cycle_clique_factor input)

def r_C10_undirected_hamiltonian_cycle_set_packing : Route (cycleProblem false) SetPackingBridge.problem :=
  .cons (cycleThreeOf false).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_set_packing_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_set_packing input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_set_packing_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions SetPackingBridge.problem (evaluate r_C10_undirected_hamiltonian_cycle_set_packing input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_set_packing input (r_C10_undirected_hamiltonian_cycle_set_packing_factor input)

def r_C10_binary_ilp_vertex_cover : Route BinaryILP.problem (SubsetDuality.problem .cover) :=
  .cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_binary_ilp_vertex_cover_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_vertex_cover input).prod=1 := rfl

def r_C10_binary_ilp_vertex_cover_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_binary_ilp_vertex_cover input)) :=
  exactWitnesses r_C10_binary_ilp_vertex_cover input (r_C10_binary_ilp_vertex_cover_factor input)

def r_C10_binary_ilp_independent_set : Route BinaryILP.problem (SubsetDuality.problem .independent) :=
  .cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_binary_ilp_independent_set_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_independent_set input).prod=1 := rfl

def r_C10_binary_ilp_independent_set_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_binary_ilp_independent_set input)) :=
  exactWitnesses r_C10_binary_ilp_independent_set input (r_C10_binary_ilp_independent_set_factor input)

def r_C10_binary_ilp_clique : Route BinaryILP.problem (SubsetDuality.problem .clique) :=
  .cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_binary_ilp_clique_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_clique input).prod=1 := rfl

def r_C10_binary_ilp_clique_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_binary_ilp_clique input)) :=
  exactWitnesses r_C10_binary_ilp_clique input (r_C10_binary_ilp_clique_factor input)

def r_C10_binary_ilp_set_packing : Route BinaryILP.problem SetPackingBridge.problem :=
  .cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_binary_ilp_set_packing_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_set_packing input).prod=1 := rfl

def r_C10_binary_ilp_set_packing_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions SetPackingBridge.problem (evaluate r_C10_binary_ilp_set_packing input)) :=
  exactWitnesses r_C10_binary_ilp_set_packing input (r_C10_binary_ilp_set_packing_factor input)

def r_C10_vertex_cover_set_packing : Route (SubsetDuality.problem .cover) SetPackingBridge.problem :=
  .cons (SubsetDuality.reduction .cover .independent).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _))

theorem r_C10_vertex_cover_set_packing_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_set_packing input).prod=1 := rfl

def r_C10_vertex_cover_set_packing_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions SetPackingBridge.problem (evaluate r_C10_vertex_cover_set_packing input)) :=
  exactWitnesses r_C10_vertex_cover_set_packing input (r_C10_vertex_cover_set_packing_factor input)

def r_C10_clique_set_packing : Route (SubsetDuality.problem .clique) SetPackingBridge.problem :=
  .cons (SubsetDuality.reduction .clique .independent).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _))

theorem r_C10_clique_set_packing_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_set_packing input).prod=1 := rfl

def r_C10_clique_set_packing_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions SetPackingBridge.problem (evaluate r_C10_clique_set_packing input)) :=
  exactWitnesses r_C10_clique_set_packing input (r_C10_clique_set_packing_factor input)

def r_C10_subset_sum_vertex_cover : Route NumericILP.sumProblem (SubsetDuality.problem .cover) :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _))))

theorem r_C10_subset_sum_vertex_cover_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_vertex_cover input).prod=1 := rfl

def r_C10_subset_sum_vertex_cover_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_subset_sum_vertex_cover input)) :=
  exactWitnesses r_C10_subset_sum_vertex_cover input (r_C10_subset_sum_vertex_cover_factor input)

def r_C10_subset_sum_independent_set : Route NumericILP.sumProblem (SubsetDuality.problem .independent) :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _)))

theorem r_C10_subset_sum_independent_set_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_independent_set input).prod=1 := rfl

def r_C10_subset_sum_independent_set_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_subset_sum_independent_set input)) :=
  exactWitnesses r_C10_subset_sum_independent_set input (r_C10_subset_sum_independent_set_factor input)

def r_C10_subset_sum_clique : Route NumericILP.sumProblem (SubsetDuality.problem .clique) :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _))))

theorem r_C10_subset_sum_clique_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_clique input).prod=1 := rfl

def r_C10_subset_sum_clique_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_subset_sum_clique input)) :=
  exactWitnesses r_C10_subset_sum_clique input (r_C10_subset_sum_clique_factor input)

def r_C10_subset_sum_set_packing : Route NumericILP.sumProblem SetPackingBridge.problem :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _))))

theorem r_C10_subset_sum_set_packing_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_set_packing input).prod=1 := rfl

def r_C10_subset_sum_set_packing_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions SetPackingBridge.problem (evaluate r_C10_subset_sum_set_packing input)) :=
  exactWitnesses r_C10_subset_sum_set_packing input (r_C10_subset_sum_set_packing_factor input)

def r_C10_knapsack_vertex_cover : Route NumericILP.knapsackProblem (SubsetDuality.problem .cover) :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _))))

theorem r_C10_knapsack_vertex_cover_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_vertex_cover input).prod=1 := rfl

def r_C10_knapsack_vertex_cover_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_knapsack_vertex_cover input)) :=
  exactWitnesses r_C10_knapsack_vertex_cover input (r_C10_knapsack_vertex_cover_factor input)

def r_C10_knapsack_independent_set : Route NumericILP.knapsackProblem (SubsetDuality.problem .independent) :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _)))

theorem r_C10_knapsack_independent_set_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_independent_set input).prod=1 := rfl

def r_C10_knapsack_independent_set_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_knapsack_independent_set input)) :=
  exactWitnesses r_C10_knapsack_independent_set input (r_C10_knapsack_independent_set_factor input)

def r_C10_knapsack_clique : Route NumericILP.knapsackProblem (SubsetDuality.problem .clique) :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _))))

theorem r_C10_knapsack_clique_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_clique input).prod=1 := rfl

def r_C10_knapsack_clique_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_knapsack_clique input)) :=
  exactWitnesses r_C10_knapsack_clique input (r_C10_knapsack_clique_factor input)

def r_C10_knapsack_set_packing : Route NumericILP.knapsackProblem SetPackingBridge.problem :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _))))

theorem r_C10_knapsack_set_packing_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_set_packing input).prod=1 := rfl

def r_C10_knapsack_set_packing_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions SetPackingBridge.problem (evaluate r_C10_knapsack_set_packing input)) :=
  exactWitnesses r_C10_knapsack_set_packing input (r_C10_knapsack_set_packing_factor input)

def r_C10_partition_vertex_cover : Route PartitionSum.problem (SubsetDuality.problem .cover) :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))))

theorem r_C10_partition_vertex_cover_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_vertex_cover input).prod=1 := rfl

def r_C10_partition_vertex_cover_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_partition_vertex_cover input)) :=
  exactWitnesses r_C10_partition_vertex_cover input (r_C10_partition_vertex_cover_factor input)

def r_C10_partition_independent_set : Route PartitionSum.problem (SubsetDuality.problem .independent) :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))))

theorem r_C10_partition_independent_set_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_independent_set input).prod=1 := rfl

def r_C10_partition_independent_set_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_partition_independent_set input)) :=
  exactWitnesses r_C10_partition_independent_set input (r_C10_partition_independent_set_factor input)

def r_C10_partition_clique : Route PartitionSum.problem (SubsetDuality.problem .clique) :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))))

theorem r_C10_partition_clique_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_clique input).prod=1 := rfl

def r_C10_partition_clique_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_partition_clique input)) :=
  exactWitnesses r_C10_partition_clique input (r_C10_partition_clique_factor input)

def r_C10_partition_set_packing : Route PartitionSum.problem SetPackingBridge.problem :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))))

theorem r_C10_partition_set_packing_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_set_packing input).prod=1 := rfl

def r_C10_partition_set_packing_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions SetPackingBridge.problem (evaluate r_C10_partition_set_packing input)) :=
  exactWitnesses r_C10_partition_set_packing input (r_C10_partition_set_packing_factor input)

def r_C10_set_packing_sat : Route SetPackingBridge.problem satProblem :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.reduction .independent).toUniform (.identity _))

theorem r_C10_set_packing_sat_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_sat input).prod=1 := rfl

def r_C10_set_packing_sat_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions satProblem (evaluate r_C10_set_packing_sat input)) :=
  exactWitnesses r_C10_set_packing_sat input (r_C10_set_packing_sat_factor input)

def r_C10_set_packing_3sat : Route SetPackingBridge.problem threeSatProblem :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.identity _))

theorem r_C10_set_packing_3sat_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_3sat input).prod=1 := rfl

def r_C10_set_packing_3sat_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions threeSatProblem (evaluate r_C10_set_packing_3sat input)) :=
  exactWitnesses r_C10_set_packing_3sat input (r_C10_set_packing_3sat_factor input)

def r_C10_set_packing_vertex_cover : Route SetPackingBridge.problem (SubsetDuality.problem .cover) :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _))

theorem r_C10_set_packing_vertex_cover_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_vertex_cover input).prod=1 := rfl

def r_C10_set_packing_vertex_cover_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_set_packing_vertex_cover input)) :=
  exactWitnesses r_C10_set_packing_vertex_cover input (r_C10_set_packing_vertex_cover_factor input)

def r_C10_set_packing_clique : Route SetPackingBridge.problem (SubsetDuality.problem .clique) :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _))

theorem r_C10_set_packing_clique_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_clique input).prod=1 := rfl

def r_C10_set_packing_clique_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_set_packing_clique input)) :=
  exactWitnesses r_C10_set_packing_clique input (r_C10_set_packing_clique_factor input)

def r_C10_set_packing_subset_sum : Route SetPackingBridge.problem NumericILP.sumProblem :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (threeSatToSum).toUniform (.identity _)))

theorem r_C10_set_packing_subset_sum_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_subset_sum input).prod=1 := rfl

def r_C10_set_packing_subset_sum_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions NumericILP.sumProblem (evaluate r_C10_set_packing_subset_sum input)) :=
  exactWitnesses r_C10_set_packing_subset_sum input (r_C10_set_packing_subset_sum_factor input)

def r_C10_set_packing_knapsack : Route SetPackingBridge.problem NumericILP.knapsackProblem :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _))))

theorem r_C10_set_packing_knapsack_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_knapsack input).prod=1 := rfl

def r_C10_set_packing_knapsack_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_set_packing_knapsack input)) :=
  exactWitnesses r_C10_set_packing_knapsack input (r_C10_set_packing_knapsack_factor input)

def r_C10_set_packing_partition : Route SetPackingBridge.problem PartitionSum.problem :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _))))

theorem r_C10_set_packing_partition_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_partition input).prod=1 := rfl

def r_C10_set_packing_partition_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions PartitionSum.problem (evaluate r_C10_set_packing_partition input)) :=
  exactWitnesses r_C10_set_packing_partition input (r_C10_set_packing_partition_factor input)

def r_C10_set_packing_finite_csp : Route SetPackingBridge.problem CSPCNF.finiteProblem :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.identity _)))

theorem r_C10_set_packing_finite_csp_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_finite_csp input).prod=1 := rfl

def r_C10_set_packing_finite_csp_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_set_packing_finite_csp input)) :=
  exactWitnesses r_C10_set_packing_finite_csp input (r_C10_set_packing_finite_csp_factor input)

def r_C10_set_packing_binary_csp : Route SetPackingBridge.problem CSPCNF.binaryProblem :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (TableTyping.toBinary).toUniform (.identity _))))

theorem r_C10_set_packing_binary_csp_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_binary_csp input).prod=1 := rfl

def r_C10_set_packing_binary_csp_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions CSPCNF.binaryProblem (evaluate r_C10_set_packing_binary_csp input)) :=
  exactWitnesses r_C10_set_packing_binary_csp input (r_C10_set_packing_binary_csp_factor input)

def r_C10_set_packing_graph_homomorphism : Route SetPackingBridge.problem (GraphMapData.problem .homomorphism) :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _))))

theorem r_C10_set_packing_graph_homomorphism_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_graph_homomorphism input).prod=1 := rfl

def r_C10_set_packing_graph_homomorphism_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_set_packing_graph_homomorphism input)) :=
  exactWitnesses r_C10_set_packing_graph_homomorphism input (r_C10_set_packing_graph_homomorphism_factor input)

def r_C10_set_packing_subgraph_isomorphism : Route SetPackingBridge.problem (GraphMapData.problem .subgraph) :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _))))

theorem r_C10_set_packing_subgraph_isomorphism_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_subgraph_isomorphism input).prod=1 := rfl

def r_C10_set_packing_subgraph_isomorphism_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_set_packing_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_set_packing_subgraph_isomorphism input (r_C10_set_packing_subgraph_isomorphism_factor input)

def r_C10_set_packing_induced_subgraph_isomorphism : Route SetPackingBridge.problem (GraphMapData.problem .induced) :=
  .cons (SetPackingBridge.toIndependent).toUniform (.cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _))))

theorem r_C10_set_packing_induced_subgraph_isomorphism_factor (input : (SetPackingBridge.problem).Instance) :
    (factorTrace r_C10_set_packing_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_set_packing_induced_subgraph_isomorphism_witnesses (input : (SetPackingBridge.problem).Instance) :
    WitnessEquiv (Solutions SetPackingBridge.problem input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_set_packing_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_set_packing_induced_subgraph_isomorphism input (r_C10_set_packing_induced_subgraph_isomorphism_factor input)

def r_C10_finite_csp_vertex_cover : Route CSPCNF.finiteProblem (SubsetDuality.problem .cover) :=
  .cons (CSPCNF.finite3SAT).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_finite_csp_vertex_cover_factor (input : (CSPCNF.finiteProblem).Instance) :
    (factorTrace r_C10_finite_csp_vertex_cover input).prod=1 := rfl

def r_C10_finite_csp_vertex_cover_witnesses (input : (CSPCNF.finiteProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.finiteProblem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_finite_csp_vertex_cover input)) :=
  exactWitnesses r_C10_finite_csp_vertex_cover input (r_C10_finite_csp_vertex_cover_factor input)

def r_C10_finite_csp_independent_set : Route CSPCNF.finiteProblem (SubsetDuality.problem .independent) :=
  .cons (CSPCNF.finite3SAT).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_finite_csp_independent_set_factor (input : (CSPCNF.finiteProblem).Instance) :
    (factorTrace r_C10_finite_csp_independent_set input).prod=1 := rfl

def r_C10_finite_csp_independent_set_witnesses (input : (CSPCNF.finiteProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.finiteProblem input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_finite_csp_independent_set input)) :=
  exactWitnesses r_C10_finite_csp_independent_set input (r_C10_finite_csp_independent_set_factor input)

def r_C10_finite_csp_clique : Route CSPCNF.finiteProblem (SubsetDuality.problem .clique) :=
  .cons (CSPCNF.finite3SAT).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_finite_csp_clique_factor (input : (CSPCNF.finiteProblem).Instance) :
    (factorTrace r_C10_finite_csp_clique input).prod=1 := rfl

def r_C10_finite_csp_clique_witnesses (input : (CSPCNF.finiteProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.finiteProblem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_finite_csp_clique input)) :=
  exactWitnesses r_C10_finite_csp_clique input (r_C10_finite_csp_clique_factor input)

def r_C10_finite_csp_set_packing : Route CSPCNF.finiteProblem SetPackingBridge.problem :=
  .cons (CSPCNF.finite3SAT).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_finite_csp_set_packing_factor (input : (CSPCNF.finiteProblem).Instance) :
    (factorTrace r_C10_finite_csp_set_packing input).prod=1 := rfl

def r_C10_finite_csp_set_packing_witnesses (input : (CSPCNF.finiteProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.finiteProblem input) (Solutions SetPackingBridge.problem (evaluate r_C10_finite_csp_set_packing input)) :=
  exactWitnesses r_C10_finite_csp_set_packing input (r_C10_finite_csp_set_packing_factor input)

def r_C10_binary_csp_vertex_cover : Route CSPCNF.binaryProblem (SubsetDuality.problem .cover) :=
  .cons (CSPCNF.binary3SAT).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_binary_csp_vertex_cover_factor (input : (CSPCNF.binaryProblem).Instance) :
    (factorTrace r_C10_binary_csp_vertex_cover input).prod=1 := rfl

def r_C10_binary_csp_vertex_cover_witnesses (input : (CSPCNF.binaryProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.binaryProblem input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_binary_csp_vertex_cover input)) :=
  exactWitnesses r_C10_binary_csp_vertex_cover input (r_C10_binary_csp_vertex_cover_factor input)

def r_C10_binary_csp_independent_set : Route CSPCNF.binaryProblem (SubsetDuality.problem .independent) :=
  .cons (CSPCNF.binary3SAT).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_binary_csp_independent_set_factor (input : (CSPCNF.binaryProblem).Instance) :
    (factorTrace r_C10_binary_csp_independent_set input).prod=1 := rfl

def r_C10_binary_csp_independent_set_witnesses (input : (CSPCNF.binaryProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.binaryProblem input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_binary_csp_independent_set input)) :=
  exactWitnesses r_C10_binary_csp_independent_set input (r_C10_binary_csp_independent_set_factor input)

def r_C10_binary_csp_clique : Route CSPCNF.binaryProblem (SubsetDuality.problem .clique) :=
  .cons (CSPCNF.binary3SAT).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_binary_csp_clique_factor (input : (CSPCNF.binaryProblem).Instance) :
    (factorTrace r_C10_binary_csp_clique input).prod=1 := rfl

def r_C10_binary_csp_clique_witnesses (input : (CSPCNF.binaryProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.binaryProblem input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_binary_csp_clique input)) :=
  exactWitnesses r_C10_binary_csp_clique input (r_C10_binary_csp_clique_factor input)

def r_C10_binary_csp_set_packing : Route CSPCNF.binaryProblem SetPackingBridge.problem :=
  .cons (CSPCNF.binary3SAT).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_binary_csp_set_packing_factor (input : (CSPCNF.binaryProblem).Instance) :
    (factorTrace r_C10_binary_csp_set_packing input).prod=1 := rfl

def r_C10_binary_csp_set_packing_witnesses (input : (CSPCNF.binaryProblem).Instance) :
    WitnessEquiv (Solutions CSPCNF.binaryProblem input) (Solutions SetPackingBridge.problem (evaluate r_C10_binary_csp_set_packing input)) :=
  exactWitnesses r_C10_binary_csp_set_packing input (r_C10_binary_csp_set_packing_factor input)

def r_C10_graph_homomorphism_vertex_cover : Route (GraphMapData.problem .homomorphism) (SubsetDuality.problem .cover) :=
  .cons (BinaryPlanCompiler.three false .homomorphism).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_graph_homomorphism_vertex_cover_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_vertex_cover input).prod=1 := rfl

def r_C10_graph_homomorphism_vertex_cover_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_graph_homomorphism_vertex_cover input)) :=
  exactWitnesses r_C10_graph_homomorphism_vertex_cover input (r_C10_graph_homomorphism_vertex_cover_factor input)

def r_C10_graph_homomorphism_independent_set : Route (GraphMapData.problem .homomorphism) (SubsetDuality.problem .independent) :=
  .cons (BinaryPlanCompiler.three false .homomorphism).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_graph_homomorphism_independent_set_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_independent_set input).prod=1 := rfl

def r_C10_graph_homomorphism_independent_set_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_graph_homomorphism_independent_set input)) :=
  exactWitnesses r_C10_graph_homomorphism_independent_set input (r_C10_graph_homomorphism_independent_set_factor input)

def r_C10_graph_homomorphism_clique : Route (GraphMapData.problem .homomorphism) (SubsetDuality.problem .clique) :=
  .cons (BinaryPlanCompiler.three false .homomorphism).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_graph_homomorphism_clique_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_clique input).prod=1 := rfl

def r_C10_graph_homomorphism_clique_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_graph_homomorphism_clique input)) :=
  exactWitnesses r_C10_graph_homomorphism_clique input (r_C10_graph_homomorphism_clique_factor input)

def r_C10_graph_homomorphism_set_packing : Route (GraphMapData.problem .homomorphism) SetPackingBridge.problem :=
  .cons (BinaryPlanCompiler.three false .homomorphism).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_graph_homomorphism_set_packing_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_set_packing input).prod=1 := rfl

def r_C10_graph_homomorphism_set_packing_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions SetPackingBridge.problem (evaluate r_C10_graph_homomorphism_set_packing input)) :=
  exactWitnesses r_C10_graph_homomorphism_set_packing input (r_C10_graph_homomorphism_set_packing_factor input)

def r_C10_subgraph_isomorphism_vertex_cover : Route (GraphMapData.problem .subgraph) (SubsetDuality.problem .cover) :=
  .cons (BinaryPlanCompiler.three false .subgraph).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_subgraph_isomorphism_vertex_cover_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_vertex_cover input).prod=1 := rfl

def r_C10_subgraph_isomorphism_vertex_cover_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_subgraph_isomorphism_vertex_cover input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_vertex_cover input (r_C10_subgraph_isomorphism_vertex_cover_factor input)

def r_C10_subgraph_isomorphism_independent_set : Route (GraphMapData.problem .subgraph) (SubsetDuality.problem .independent) :=
  .cons (BinaryPlanCompiler.three false .subgraph).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_subgraph_isomorphism_independent_set_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_independent_set input).prod=1 := rfl

def r_C10_subgraph_isomorphism_independent_set_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_subgraph_isomorphism_independent_set input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_independent_set input (r_C10_subgraph_isomorphism_independent_set_factor input)

def r_C10_subgraph_isomorphism_clique : Route (GraphMapData.problem .subgraph) (SubsetDuality.problem .clique) :=
  .cons (BinaryPlanCompiler.three false .subgraph).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_subgraph_isomorphism_clique_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_clique input).prod=1 := rfl

def r_C10_subgraph_isomorphism_clique_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_subgraph_isomorphism_clique input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_clique input (r_C10_subgraph_isomorphism_clique_factor input)

def r_C10_subgraph_isomorphism_set_packing : Route (GraphMapData.problem .subgraph) SetPackingBridge.problem :=
  .cons (BinaryPlanCompiler.three false .subgraph).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_subgraph_isomorphism_set_packing_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_set_packing input).prod=1 := rfl

def r_C10_subgraph_isomorphism_set_packing_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions SetPackingBridge.problem (evaluate r_C10_subgraph_isomorphism_set_packing input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_set_packing input (r_C10_subgraph_isomorphism_set_packing_factor input)

def r_C10_induced_subgraph_isomorphism_vertex_cover : Route (GraphMapData.problem .induced) (SubsetDuality.problem .cover) :=
  .cons (BinaryPlanCompiler.three false .induced).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .cover).toUniform (.identity _)))

theorem r_C10_induced_subgraph_isomorphism_vertex_cover_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_vertex_cover input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_vertex_cover_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions (SubsetDuality.problem .cover) (evaluate r_C10_induced_subgraph_isomorphism_vertex_cover input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_vertex_cover input (r_C10_induced_subgraph_isomorphism_vertex_cover_factor input)

def r_C10_induced_subgraph_isomorphism_independent_set : Route (GraphMapData.problem .induced) (SubsetDuality.problem .independent) :=
  .cons (BinaryPlanCompiler.three false .induced).toUniform (.cons (SatIndependentSet.reduction).toUniform (.identity _))

theorem r_C10_induced_subgraph_isomorphism_independent_set_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_independent_set input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_independent_set_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions (SubsetDuality.problem .independent) (evaluate r_C10_induced_subgraph_isomorphism_independent_set input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_independent_set input (r_C10_induced_subgraph_isomorphism_independent_set_factor input)

def r_C10_induced_subgraph_isomorphism_clique : Route (GraphMapData.problem .induced) (SubsetDuality.problem .clique) :=
  .cons (BinaryPlanCompiler.three false .induced).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SubsetDuality.reduction .independent .clique).toUniform (.identity _)))

theorem r_C10_induced_subgraph_isomorphism_clique_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_clique input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_clique_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions (SubsetDuality.problem .clique) (evaluate r_C10_induced_subgraph_isomorphism_clique input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_clique input (r_C10_induced_subgraph_isomorphism_clique_factor input)

def r_C10_induced_subgraph_isomorphism_set_packing : Route (GraphMapData.problem .induced) SetPackingBridge.problem :=
  .cons (BinaryPlanCompiler.three false .induced).toUniform (.cons (SatIndependentSet.reduction).toUniform (.cons (SetPackingBridge.toPacking).toUniform (.identity _)))

theorem r_C10_induced_subgraph_isomorphism_set_packing_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_set_packing input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_set_packing_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions SetPackingBridge.problem (evaluate r_C10_induced_subgraph_isomorphism_set_packing input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_set_packing input (r_C10_induced_subgraph_isomorphism_set_packing_factor input)

end NPFormal.RegisteredSubsetDestinations
