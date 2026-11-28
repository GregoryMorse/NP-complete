import NPFormal.Hamiltonian.TypedGraphRoutes
import NPFormal.GraphMap.GraphMapTables
import NPFormal.GraphMap.OrderedGraphMap
import NPFormal.GraphMap.BinaryPlanCompiler
import NPFormal.GraphSubset.ResolvedSubsetCardinality
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RegisteredGraphMapRoutes
open ReductionRoute NumericRoutes TypedGraphRoutes

def r_C10_sat_graph_homomorphism : Route satProblem (GraphMapData.problem .homomorphism) :=
  .cons (TableTyping.satToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _))

theorem r_C10_sat_graph_homomorphism_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_graph_homomorphism input).prod=1 := rfl

def r_C10_sat_graph_homomorphism_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_sat_graph_homomorphism input)) :=
  exactWitnesses r_C10_sat_graph_homomorphism input (r_C10_sat_graph_homomorphism_factor input)

def r_C10_sat_subgraph_isomorphism : Route satProblem (GraphMapData.problem .subgraph) :=
  .cons (TableTyping.satToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _))

theorem r_C10_sat_subgraph_isomorphism_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_subgraph_isomorphism input).prod=1 := rfl

def r_C10_sat_subgraph_isomorphism_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_sat_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_sat_subgraph_isomorphism input (r_C10_sat_subgraph_isomorphism_factor input)

def r_C10_sat_induced_subgraph_isomorphism : Route satProblem (GraphMapData.problem .induced) :=
  .cons (TableTyping.satToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _))

theorem r_C10_sat_induced_subgraph_isomorphism_factor (input : (satProblem).Instance) :
    (factorTrace r_C10_sat_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_sat_induced_subgraph_isomorphism_witnesses (input : (satProblem).Instance) :
    WitnessEquiv (Solutions satProblem input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_sat_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_sat_induced_subgraph_isomorphism input (r_C10_sat_induced_subgraph_isomorphism_factor input)

def r_C10_3sat_graph_homomorphism : Route threeSatProblem (GraphMapData.problem .homomorphism) :=
  .cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _))

theorem r_C10_3sat_graph_homomorphism_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_graph_homomorphism input).prod=1 := rfl

def r_C10_3sat_graph_homomorphism_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_3sat_graph_homomorphism input)) :=
  exactWitnesses r_C10_3sat_graph_homomorphism input (r_C10_3sat_graph_homomorphism_factor input)

def r_C10_3sat_subgraph_isomorphism : Route threeSatProblem (GraphMapData.problem .subgraph) :=
  .cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _))

theorem r_C10_3sat_subgraph_isomorphism_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_subgraph_isomorphism input).prod=1 := rfl

def r_C10_3sat_subgraph_isomorphism_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_3sat_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_3sat_subgraph_isomorphism input (r_C10_3sat_subgraph_isomorphism_factor input)

def r_C10_3sat_induced_subgraph_isomorphism : Route threeSatProblem (GraphMapData.problem .induced) :=
  .cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _))

theorem r_C10_3sat_induced_subgraph_isomorphism_factor (input : (threeSatProblem).Instance) :
    (factorTrace r_C10_3sat_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_3sat_induced_subgraph_isomorphism_witnesses (input : (threeSatProblem).Instance) :
    WitnessEquiv (Solutions threeSatProblem input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_3sat_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_3sat_induced_subgraph_isomorphism input (r_C10_3sat_induced_subgraph_isomorphism_factor input)

def r_C10_directed_hamiltonian_cycle_graph_homomorphism : Route (cycleProblem true) (GraphMapData.problem .homomorphism) :=
  .cons (cycleThreeOf true).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_graph_homomorphism_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_graph_homomorphism input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_graph_homomorphism_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_directed_hamiltonian_cycle_graph_homomorphism input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_graph_homomorphism input (r_C10_directed_hamiltonian_cycle_graph_homomorphism_factor input)

def r_C10_directed_hamiltonian_cycle_subgraph_isomorphism : Route (cycleProblem true) (GraphMapData.problem .subgraph) :=
  .cons (cycleThreeOf true).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_subgraph_isomorphism_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_subgraph_isomorphism input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_subgraph_isomorphism_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_directed_hamiltonian_cycle_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_subgraph_isomorphism input (r_C10_directed_hamiltonian_cycle_subgraph_isomorphism_factor input)

def r_C10_directed_hamiltonian_cycle_induced_subgraph_isomorphism : Route (cycleProblem true) (GraphMapData.problem .induced) :=
  .cons (cycleThreeOf true).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _)))

theorem r_C10_directed_hamiltonian_cycle_induced_subgraph_isomorphism_factor (input : ((cycleProblem true)).Instance) :
    (factorTrace r_C10_directed_hamiltonian_cycle_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_directed_hamiltonian_cycle_induced_subgraph_isomorphism_witnesses (input : ((cycleProblem true)).Instance) :
    WitnessEquiv (Solutions (cycleProblem true) input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_directed_hamiltonian_cycle_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_directed_hamiltonian_cycle_induced_subgraph_isomorphism input (r_C10_directed_hamiltonian_cycle_induced_subgraph_isomorphism_factor input)

def r_C10_undirected_hamiltonian_cycle_graph_homomorphism : Route (cycleProblem false) (GraphMapData.problem .homomorphism) :=
  .cons (cycleThreeOf false).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_graph_homomorphism_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_graph_homomorphism input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_graph_homomorphism_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_undirected_hamiltonian_cycle_graph_homomorphism input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_graph_homomorphism input (r_C10_undirected_hamiltonian_cycle_graph_homomorphism_factor input)

def r_C10_undirected_hamiltonian_cycle_subgraph_isomorphism : Route (cycleProblem false) (GraphMapData.problem .subgraph) :=
  .cons (cycleThreeOf false).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_subgraph_isomorphism_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_subgraph_isomorphism input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_subgraph_isomorphism_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_undirected_hamiltonian_cycle_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_subgraph_isomorphism input (r_C10_undirected_hamiltonian_cycle_subgraph_isomorphism_factor input)

def r_C10_undirected_hamiltonian_cycle_induced_subgraph_isomorphism : Route (cycleProblem false) (GraphMapData.problem .induced) :=
  .cons (cycleThreeOf false).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _)))

theorem r_C10_undirected_hamiltonian_cycle_induced_subgraph_isomorphism_factor (input : ((cycleProblem false)).Instance) :
    (factorTrace r_C10_undirected_hamiltonian_cycle_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_undirected_hamiltonian_cycle_induced_subgraph_isomorphism_witnesses (input : ((cycleProblem false)).Instance) :
    WitnessEquiv (Solutions (cycleProblem false) input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_undirected_hamiltonian_cycle_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_undirected_hamiltonian_cycle_induced_subgraph_isomorphism input (r_C10_undirected_hamiltonian_cycle_induced_subgraph_isomorphism_factor input)

def r_C10_binary_ilp_graph_homomorphism : Route BinaryILP.problem (GraphMapData.problem .homomorphism) :=
  .cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _)))

theorem r_C10_binary_ilp_graph_homomorphism_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_graph_homomorphism input).prod=1 := rfl

def r_C10_binary_ilp_graph_homomorphism_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_binary_ilp_graph_homomorphism input)) :=
  exactWitnesses r_C10_binary_ilp_graph_homomorphism input (r_C10_binary_ilp_graph_homomorphism_factor input)

def r_C10_binary_ilp_subgraph_isomorphism : Route BinaryILP.problem (GraphMapData.problem .subgraph) :=
  .cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _)))

theorem r_C10_binary_ilp_subgraph_isomorphism_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_subgraph_isomorphism input).prod=1 := rfl

def r_C10_binary_ilp_subgraph_isomorphism_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_binary_ilp_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_binary_ilp_subgraph_isomorphism input (r_C10_binary_ilp_subgraph_isomorphism_factor input)

def r_C10_binary_ilp_induced_subgraph_isomorphism : Route BinaryILP.problem (GraphMapData.problem .induced) :=
  .cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _)))

theorem r_C10_binary_ilp_induced_subgraph_isomorphism_factor (input : (BinaryILP.problem).Instance) :
    (factorTrace r_C10_binary_ilp_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_binary_ilp_induced_subgraph_isomorphism_witnesses (input : (BinaryILP.problem).Instance) :
    WitnessEquiv (Solutions BinaryILP.problem input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_binary_ilp_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_binary_ilp_induced_subgraph_isomorphism input (r_C10_binary_ilp_induced_subgraph_isomorphism_factor input)

def r_C10_vertex_cover_graph_homomorphism : Route (SubsetDuality.problem .cover) (GraphMapData.problem .homomorphism) :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _)))

theorem r_C10_vertex_cover_graph_homomorphism_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_graph_homomorphism input).prod=1 := rfl

def r_C10_vertex_cover_graph_homomorphism_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_vertex_cover_graph_homomorphism input)) :=
  exactWitnesses r_C10_vertex_cover_graph_homomorphism input (r_C10_vertex_cover_graph_homomorphism_factor input)

def r_C10_vertex_cover_subgraph_isomorphism : Route (SubsetDuality.problem .cover) (GraphMapData.problem .subgraph) :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _)))

theorem r_C10_vertex_cover_subgraph_isomorphism_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_subgraph_isomorphism input).prod=1 := rfl

def r_C10_vertex_cover_subgraph_isomorphism_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_vertex_cover_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_vertex_cover_subgraph_isomorphism input (r_C10_vertex_cover_subgraph_isomorphism_factor input)

def r_C10_vertex_cover_induced_subgraph_isomorphism : Route (SubsetDuality.problem .cover) (GraphMapData.problem .induced) :=
  .cons (ResolvedSubsetCardinality.three .cover).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _)))

theorem r_C10_vertex_cover_induced_subgraph_isomorphism_factor (input : ((SubsetDuality.problem .cover)).Instance) :
    (factorTrace r_C10_vertex_cover_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_vertex_cover_induced_subgraph_isomorphism_witnesses (input : ((SubsetDuality.problem .cover)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .cover) input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_vertex_cover_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_vertex_cover_induced_subgraph_isomorphism input (r_C10_vertex_cover_induced_subgraph_isomorphism_factor input)

def r_C10_independent_set_graph_homomorphism : Route (SubsetDuality.problem .independent) (GraphMapData.problem .homomorphism) :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _)))

theorem r_C10_independent_set_graph_homomorphism_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_graph_homomorphism input).prod=1 := rfl

def r_C10_independent_set_graph_homomorphism_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_independent_set_graph_homomorphism input)) :=
  exactWitnesses r_C10_independent_set_graph_homomorphism input (r_C10_independent_set_graph_homomorphism_factor input)

def r_C10_independent_set_subgraph_isomorphism : Route (SubsetDuality.problem .independent) (GraphMapData.problem .subgraph) :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _)))

theorem r_C10_independent_set_subgraph_isomorphism_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_subgraph_isomorphism input).prod=1 := rfl

def r_C10_independent_set_subgraph_isomorphism_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_independent_set_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_independent_set_subgraph_isomorphism input (r_C10_independent_set_subgraph_isomorphism_factor input)

def r_C10_independent_set_induced_subgraph_isomorphism : Route (SubsetDuality.problem .independent) (GraphMapData.problem .induced) :=
  .cons (ResolvedSubsetCardinality.three .independent).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _)))

theorem r_C10_independent_set_induced_subgraph_isomorphism_factor (input : ((SubsetDuality.problem .independent)).Instance) :
    (factorTrace r_C10_independent_set_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_independent_set_induced_subgraph_isomorphism_witnesses (input : ((SubsetDuality.problem .independent)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_independent_set_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_independent_set_induced_subgraph_isomorphism input (r_C10_independent_set_induced_subgraph_isomorphism_factor input)

def r_C10_clique_graph_homomorphism : Route (SubsetDuality.problem .clique) (GraphMapData.problem .homomorphism) :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _)))

theorem r_C10_clique_graph_homomorphism_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_graph_homomorphism input).prod=1 := rfl

def r_C10_clique_graph_homomorphism_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_clique_graph_homomorphism input)) :=
  exactWitnesses r_C10_clique_graph_homomorphism input (r_C10_clique_graph_homomorphism_factor input)

def r_C10_clique_subgraph_isomorphism : Route (SubsetDuality.problem .clique) (GraphMapData.problem .subgraph) :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _)))

theorem r_C10_clique_subgraph_isomorphism_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_subgraph_isomorphism input).prod=1 := rfl

def r_C10_clique_subgraph_isomorphism_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_clique_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_clique_subgraph_isomorphism input (r_C10_clique_subgraph_isomorphism_factor input)

def r_C10_clique_induced_subgraph_isomorphism : Route (SubsetDuality.problem .clique) (GraphMapData.problem .induced) :=
  .cons (ResolvedSubsetCardinality.three .clique).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _)))

theorem r_C10_clique_induced_subgraph_isomorphism_factor (input : ((SubsetDuality.problem .clique)).Instance) :
    (factorTrace r_C10_clique_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_clique_induced_subgraph_isomorphism_witnesses (input : ((SubsetDuality.problem .clique)).Instance) :
    WitnessEquiv (Solutions (SubsetDuality.problem .clique) input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_clique_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_clique_induced_subgraph_isomorphism input (r_C10_clique_induced_subgraph_isomorphism_factor input)

def r_C10_subset_sum_graph_homomorphism : Route NumericILP.sumProblem (GraphMapData.problem .homomorphism) :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _))))

theorem r_C10_subset_sum_graph_homomorphism_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_graph_homomorphism input).prod=1 := rfl

def r_C10_subset_sum_graph_homomorphism_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_subset_sum_graph_homomorphism input)) :=
  exactWitnesses r_C10_subset_sum_graph_homomorphism input (r_C10_subset_sum_graph_homomorphism_factor input)

def r_C10_subset_sum_subgraph_isomorphism : Route NumericILP.sumProblem (GraphMapData.problem .subgraph) :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _))))

theorem r_C10_subset_sum_subgraph_isomorphism_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_subgraph_isomorphism input).prod=1 := rfl

def r_C10_subset_sum_subgraph_isomorphism_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_subset_sum_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_subset_sum_subgraph_isomorphism input (r_C10_subset_sum_subgraph_isomorphism_factor input)

def r_C10_subset_sum_induced_subgraph_isomorphism : Route NumericILP.sumProblem (GraphMapData.problem .induced) :=
  .cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _))))

theorem r_C10_subset_sum_induced_subgraph_isomorphism_factor (input : (NumericILP.sumProblem).Instance) :
    (factorTrace r_C10_subset_sum_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_subset_sum_induced_subgraph_isomorphism_witnesses (input : (NumericILP.sumProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.sumProblem input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_subset_sum_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_subset_sum_induced_subgraph_isomorphism input (r_C10_subset_sum_induced_subgraph_isomorphism_factor input)

def r_C10_knapsack_graph_homomorphism : Route NumericILP.knapsackProblem (GraphMapData.problem .homomorphism) :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _))))

theorem r_C10_knapsack_graph_homomorphism_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_graph_homomorphism input).prod=1 := rfl

def r_C10_knapsack_graph_homomorphism_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_knapsack_graph_homomorphism input)) :=
  exactWitnesses r_C10_knapsack_graph_homomorphism input (r_C10_knapsack_graph_homomorphism_factor input)

def r_C10_knapsack_subgraph_isomorphism : Route NumericILP.knapsackProblem (GraphMapData.problem .subgraph) :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _))))

theorem r_C10_knapsack_subgraph_isomorphism_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_subgraph_isomorphism input).prod=1 := rfl

def r_C10_knapsack_subgraph_isomorphism_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_knapsack_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_knapsack_subgraph_isomorphism input (r_C10_knapsack_subgraph_isomorphism_factor input)

def r_C10_knapsack_induced_subgraph_isomorphism : Route NumericILP.knapsackProblem (GraphMapData.problem .induced) :=
  .cons (NumericILP.knapsackReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _))))

theorem r_C10_knapsack_induced_subgraph_isomorphism_factor (input : (NumericILP.knapsackProblem).Instance) :
    (factorTrace r_C10_knapsack_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_knapsack_induced_subgraph_isomorphism_witnesses (input : (NumericILP.knapsackProblem).Instance) :
    WitnessEquiv (Solutions NumericILP.knapsackProblem input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_knapsack_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_knapsack_induced_subgraph_isomorphism input (r_C10_knapsack_induced_subgraph_isomorphism_factor input)

def r_C10_partition_graph_homomorphism : Route PartitionSum.problem (GraphMapData.problem .homomorphism) :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .homomorphism).toUniform (.identity _)))))

theorem r_C10_partition_graph_homomorphism_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_graph_homomorphism input).prod=1 := rfl

def r_C10_partition_graph_homomorphism_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_partition_graph_homomorphism input)) :=
  exactWitnesses r_C10_partition_graph_homomorphism input (r_C10_partition_graph_homomorphism_factor input)

def r_C10_partition_subgraph_isomorphism : Route PartitionSum.problem (GraphMapData.problem .subgraph) :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .subgraph).toUniform (.identity _)))))

theorem r_C10_partition_subgraph_isomorphism_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_subgraph_isomorphism input).prod=1 := rfl

def r_C10_partition_subgraph_isomorphism_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_partition_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_partition_subgraph_isomorphism input (r_C10_partition_subgraph_isomorphism_factor input)

def r_C10_partition_induced_subgraph_isomorphism : Route PartitionSum.problem (GraphMapData.problem .induced) :=
  .cons (PartitionPacked.reduction).toUniform (.cons (NumericILP.sumReduction).toUniform (.cons (ilpToThreeSat).toUniform (.cons (TableTyping.threeToCSP).toUniform (.cons (OrderedGraphMap.finite .induced).toUniform (.identity _)))))

theorem r_C10_partition_induced_subgraph_isomorphism_factor (input : (PartitionSum.problem).Instance) :
    (factorTrace r_C10_partition_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_partition_induced_subgraph_isomorphism_witnesses (input : (PartitionSum.problem).Instance) :
    WitnessEquiv (Solutions PartitionSum.problem input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_partition_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_partition_induced_subgraph_isomorphism input (r_C10_partition_induced_subgraph_isomorphism_factor input)

def r_C10_graph_homomorphism_subset_sum : Route (GraphMapData.problem .homomorphism) NumericILP.sumProblem :=
  .cons (BinaryPlanCompiler.three false .homomorphism).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_graph_homomorphism_subset_sum_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_subset_sum input).prod=1 := rfl

def r_C10_graph_homomorphism_subset_sum_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions NumericILP.sumProblem (evaluate r_C10_graph_homomorphism_subset_sum input)) :=
  exactWitnesses r_C10_graph_homomorphism_subset_sum input (r_C10_graph_homomorphism_subset_sum_factor input)

def r_C10_graph_homomorphism_knapsack : Route (GraphMapData.problem .homomorphism) NumericILP.knapsackProblem :=
  .cons (BinaryPlanCompiler.three false .homomorphism).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_graph_homomorphism_knapsack_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_knapsack input).prod=1 := rfl

def r_C10_graph_homomorphism_knapsack_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_graph_homomorphism_knapsack input)) :=
  exactWitnesses r_C10_graph_homomorphism_knapsack input (r_C10_graph_homomorphism_knapsack_factor input)

def r_C10_graph_homomorphism_partition : Route (GraphMapData.problem .homomorphism) PartitionSum.problem :=
  .cons (BinaryPlanCompiler.three false .homomorphism).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_graph_homomorphism_partition_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_partition input).prod=1 := rfl

def r_C10_graph_homomorphism_partition_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions PartitionSum.problem (evaluate r_C10_graph_homomorphism_partition input)) :=
  exactWitnesses r_C10_graph_homomorphism_partition input (r_C10_graph_homomorphism_partition_factor input)

def r_C10_graph_homomorphism_finite_csp : Route (GraphMapData.problem .homomorphism) CSPCNF.finiteProblem :=
  .cons (GraphMapTables.toBinary .homomorphism).toUniform (.cons (TableTyping.toFinite).toUniform (.identity _))

theorem r_C10_graph_homomorphism_finite_csp_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_finite_csp input).prod=1 := rfl

def r_C10_graph_homomorphism_finite_csp_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_graph_homomorphism_finite_csp input)) :=
  exactWitnesses r_C10_graph_homomorphism_finite_csp input (r_C10_graph_homomorphism_finite_csp_factor input)

def r_C10_graph_homomorphism_subgraph_isomorphism : Route (GraphMapData.problem .homomorphism) (GraphMapData.problem .subgraph) :=
  .cons (GraphMapTables.toBinary .homomorphism).toUniform (.cons (OrderedGraphMap.binary .subgraph).toUniform (.identity _))

theorem r_C10_graph_homomorphism_subgraph_isomorphism_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_subgraph_isomorphism input).prod=1 := rfl

def r_C10_graph_homomorphism_subgraph_isomorphism_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_graph_homomorphism_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_graph_homomorphism_subgraph_isomorphism input (r_C10_graph_homomorphism_subgraph_isomorphism_factor input)

def r_C10_graph_homomorphism_induced_subgraph_isomorphism : Route (GraphMapData.problem .homomorphism) (GraphMapData.problem .induced) :=
  .cons (GraphMapTables.toBinary .homomorphism).toUniform (.cons (OrderedGraphMap.binary .induced).toUniform (.identity _))

theorem r_C10_graph_homomorphism_induced_subgraph_isomorphism_factor (input : ((GraphMapData.problem .homomorphism)).Instance) :
    (factorTrace r_C10_graph_homomorphism_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_graph_homomorphism_induced_subgraph_isomorphism_witnesses (input : ((GraphMapData.problem .homomorphism)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .homomorphism) input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_graph_homomorphism_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_graph_homomorphism_induced_subgraph_isomorphism input (r_C10_graph_homomorphism_induced_subgraph_isomorphism_factor input)

def r_C10_subgraph_isomorphism_subset_sum : Route (GraphMapData.problem .subgraph) NumericILP.sumProblem :=
  .cons (BinaryPlanCompiler.three false .subgraph).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_subgraph_isomorphism_subset_sum_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_subset_sum input).prod=1 := rfl

def r_C10_subgraph_isomorphism_subset_sum_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions NumericILP.sumProblem (evaluate r_C10_subgraph_isomorphism_subset_sum input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_subset_sum input (r_C10_subgraph_isomorphism_subset_sum_factor input)

def r_C10_subgraph_isomorphism_knapsack : Route (GraphMapData.problem .subgraph) NumericILP.knapsackProblem :=
  .cons (BinaryPlanCompiler.three false .subgraph).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_subgraph_isomorphism_knapsack_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_knapsack input).prod=1 := rfl

def r_C10_subgraph_isomorphism_knapsack_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_subgraph_isomorphism_knapsack input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_knapsack input (r_C10_subgraph_isomorphism_knapsack_factor input)

def r_C10_subgraph_isomorphism_partition : Route (GraphMapData.problem .subgraph) PartitionSum.problem :=
  .cons (BinaryPlanCompiler.three false .subgraph).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_subgraph_isomorphism_partition_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_partition input).prod=1 := rfl

def r_C10_subgraph_isomorphism_partition_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions PartitionSum.problem (evaluate r_C10_subgraph_isomorphism_partition input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_partition input (r_C10_subgraph_isomorphism_partition_factor input)

def r_C10_subgraph_isomorphism_finite_csp : Route (GraphMapData.problem .subgraph) CSPCNF.finiteProblem :=
  .cons (GraphMapTables.toBinary .subgraph).toUniform (.cons (TableTyping.toFinite).toUniform (.identity _))

theorem r_C10_subgraph_isomorphism_finite_csp_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_finite_csp input).prod=1 := rfl

def r_C10_subgraph_isomorphism_finite_csp_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_subgraph_isomorphism_finite_csp input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_finite_csp input (r_C10_subgraph_isomorphism_finite_csp_factor input)

def r_C10_subgraph_isomorphism_graph_homomorphism : Route (GraphMapData.problem .subgraph) (GraphMapData.problem .homomorphism) :=
  .cons (GraphMapTables.toBinary .subgraph).toUniform (.cons (OrderedGraphMap.binary .homomorphism).toUniform (.identity _))

theorem r_C10_subgraph_isomorphism_graph_homomorphism_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_graph_homomorphism input).prod=1 := rfl

def r_C10_subgraph_isomorphism_graph_homomorphism_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_subgraph_isomorphism_graph_homomorphism input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_graph_homomorphism input (r_C10_subgraph_isomorphism_graph_homomorphism_factor input)

def r_C10_subgraph_isomorphism_induced_subgraph_isomorphism : Route (GraphMapData.problem .subgraph) (GraphMapData.problem .induced) :=
  .cons (GraphMapTables.toBinary .subgraph).toUniform (.cons (OrderedGraphMap.binary .induced).toUniform (.identity _))

theorem r_C10_subgraph_isomorphism_induced_subgraph_isomorphism_factor (input : ((GraphMapData.problem .subgraph)).Instance) :
    (factorTrace r_C10_subgraph_isomorphism_induced_subgraph_isomorphism input).prod=1 := rfl

def r_C10_subgraph_isomorphism_induced_subgraph_isomorphism_witnesses (input : ((GraphMapData.problem .subgraph)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .subgraph) input) (Solutions (GraphMapData.problem .induced) (evaluate r_C10_subgraph_isomorphism_induced_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_subgraph_isomorphism_induced_subgraph_isomorphism input (r_C10_subgraph_isomorphism_induced_subgraph_isomorphism_factor input)

def r_C10_induced_subgraph_isomorphism_subset_sum : Route (GraphMapData.problem .induced) NumericILP.sumProblem :=
  .cons (BinaryPlanCompiler.three false .induced).toUniform (.cons (threeSatToSum).toUniform (.identity _))

theorem r_C10_induced_subgraph_isomorphism_subset_sum_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_subset_sum input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_subset_sum_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions NumericILP.sumProblem (evaluate r_C10_induced_subgraph_isomorphism_subset_sum input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_subset_sum input (r_C10_induced_subgraph_isomorphism_subset_sum_factor input)

def r_C10_induced_subgraph_isomorphism_knapsack : Route (GraphMapData.problem .induced) NumericILP.knapsackProblem :=
  .cons (BinaryPlanCompiler.three false .induced).toUniform (.cons (threeSatToSum).toUniform (.cons (NumericILP.sumToKnapsackReduction).toUniform (.identity _)))

theorem r_C10_induced_subgraph_isomorphism_knapsack_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_knapsack input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_knapsack_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions NumericILP.knapsackProblem (evaluate r_C10_induced_subgraph_isomorphism_knapsack input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_knapsack input (r_C10_induced_subgraph_isomorphism_knapsack_factor input)

def r_C10_induced_subgraph_isomorphism_partition : Route (GraphMapData.problem .induced) PartitionSum.problem :=
  .cons (BinaryPlanCompiler.three false .induced).toUniform (.cons (threeSatToSum).toUniform (.cons (bufferedPartition).toUniform (.identity _)))

theorem r_C10_induced_subgraph_isomorphism_partition_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_partition input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_partition_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions PartitionSum.problem (evaluate r_C10_induced_subgraph_isomorphism_partition input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_partition input (r_C10_induced_subgraph_isomorphism_partition_factor input)

def r_C10_induced_subgraph_isomorphism_finite_csp : Route (GraphMapData.problem .induced) CSPCNF.finiteProblem :=
  .cons (GraphMapTables.toBinary .induced).toUniform (.cons (TableTyping.toFinite).toUniform (.identity _))

theorem r_C10_induced_subgraph_isomorphism_finite_csp_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_finite_csp input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_finite_csp_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions CSPCNF.finiteProblem (evaluate r_C10_induced_subgraph_isomorphism_finite_csp input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_finite_csp input (r_C10_induced_subgraph_isomorphism_finite_csp_factor input)

def r_C10_induced_subgraph_isomorphism_graph_homomorphism : Route (GraphMapData.problem .induced) (GraphMapData.problem .homomorphism) :=
  .cons (GraphMapTables.toBinary .induced).toUniform (.cons (OrderedGraphMap.binary .homomorphism).toUniform (.identity _))

theorem r_C10_induced_subgraph_isomorphism_graph_homomorphism_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_graph_homomorphism input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_graph_homomorphism_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions (GraphMapData.problem .homomorphism) (evaluate r_C10_induced_subgraph_isomorphism_graph_homomorphism input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_graph_homomorphism input (r_C10_induced_subgraph_isomorphism_graph_homomorphism_factor input)

def r_C10_induced_subgraph_isomorphism_subgraph_isomorphism : Route (GraphMapData.problem .induced) (GraphMapData.problem .subgraph) :=
  .cons (GraphMapTables.toBinary .induced).toUniform (.cons (OrderedGraphMap.binary .subgraph).toUniform (.identity _))

theorem r_C10_induced_subgraph_isomorphism_subgraph_isomorphism_factor (input : ((GraphMapData.problem .induced)).Instance) :
    (factorTrace r_C10_induced_subgraph_isomorphism_subgraph_isomorphism input).prod=1 := rfl

def r_C10_induced_subgraph_isomorphism_subgraph_isomorphism_witnesses (input : ((GraphMapData.problem .induced)).Instance) :
    WitnessEquiv (Solutions (GraphMapData.problem .induced) input) (Solutions (GraphMapData.problem .subgraph) (evaluate r_C10_induced_subgraph_isomorphism_subgraph_isomorphism input)) :=
  exactWitnesses r_C10_induced_subgraph_isomorphism_subgraph_isomorphism input (r_C10_induced_subgraph_isomorphism_subgraph_isomorphism_factor input)

end NPFormal.RegisteredGraphMapRoutes
