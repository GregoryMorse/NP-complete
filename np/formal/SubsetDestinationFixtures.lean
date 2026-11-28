import NPFormal.GraphSubset.RegisteredSubsetDestinations
import NPFormal.Testing.CSPRouteProbes
import NPFormal.Testing.SetPackingProbes
open Lean NPFormal NPFormal.RegisteredSubsetDestinations NPFormal.CSPRouteProbes
def main : IO Unit := do
  let finite ← IO.ofExcept finiteSamples
  let binary ← IO.ofExcept binarySamples
  probes "C10-sat-vertex-cover" r_C10_sat_vertex_cover r_C10_sat_vertex_cover_factor (ofBoolean NumericRouteProbes.sat) (subsetView .cover)
  probes "C10-sat-independent-set" r_C10_sat_independent_set r_C10_sat_independent_set_factor (ofBoolean NumericRouteProbes.sat) (subsetView .independent)
  probes "C10-sat-clique" r_C10_sat_clique r_C10_sat_clique_factor (ofBoolean NumericRouteProbes.sat) (subsetView .clique)
  probes "C10-3sat-vertex-cover" r_C10_3sat_vertex_cover r_C10_3sat_vertex_cover_factor (ofBoolean NumericRouteProbes.three) (subsetView .cover)
  probes "C10-3sat-clique" r_C10_3sat_clique r_C10_3sat_clique_factor (ofBoolean NumericRouteProbes.three) (subsetView .clique)
  probes "C10-3sat-set-packing" r_C10_3sat_set_packing r_C10_3sat_set_packing_factor (ofBoolean NumericRouteProbes.three) SetPackingProbes.packingView
  probes "C10-directed-hamiltonian-cycle-vertex-cover" r_C10_directed_hamiltonian_cycle_vertex_cover r_C10_directed_hamiltonian_cycle_vertex_cover_factor (graphView true) (subsetView .cover)
  probes "C10-directed-hamiltonian-cycle-independent-set" r_C10_directed_hamiltonian_cycle_independent_set r_C10_directed_hamiltonian_cycle_independent_set_factor (graphView true) (subsetView .independent)
  probes "C10-directed-hamiltonian-cycle-clique" r_C10_directed_hamiltonian_cycle_clique r_C10_directed_hamiltonian_cycle_clique_factor (graphView true) (subsetView .clique)
  probes "C10-directed-hamiltonian-cycle-set-packing" r_C10_directed_hamiltonian_cycle_set_packing r_C10_directed_hamiltonian_cycle_set_packing_factor (graphView true) SetPackingProbes.packingView
  probes "C10-undirected-hamiltonian-cycle-vertex-cover" r_C10_undirected_hamiltonian_cycle_vertex_cover r_C10_undirected_hamiltonian_cycle_vertex_cover_factor (graphView false) (subsetView .cover)
  probes "C10-undirected-hamiltonian-cycle-independent-set" r_C10_undirected_hamiltonian_cycle_independent_set r_C10_undirected_hamiltonian_cycle_independent_set_factor (graphView false) (subsetView .independent)
  probes "C10-undirected-hamiltonian-cycle-clique" r_C10_undirected_hamiltonian_cycle_clique r_C10_undirected_hamiltonian_cycle_clique_factor (graphView false) (subsetView .clique)
  probes "C10-undirected-hamiltonian-cycle-set-packing" r_C10_undirected_hamiltonian_cycle_set_packing r_C10_undirected_hamiltonian_cycle_set_packing_factor (graphView false) SetPackingProbes.packingView
  probes "C10-binary-ilp-vertex-cover" r_C10_binary_ilp_vertex_cover r_C10_binary_ilp_vertex_cover_factor (ofBoolean NumericRouteProbes.ilp) (subsetView .cover)
  probes "C10-binary-ilp-independent-set" r_C10_binary_ilp_independent_set r_C10_binary_ilp_independent_set_factor (ofBoolean NumericRouteProbes.ilp) (subsetView .independent)
  probes "C10-binary-ilp-clique" r_C10_binary_ilp_clique r_C10_binary_ilp_clique_factor (ofBoolean NumericRouteProbes.ilp) (subsetView .clique)
  probes "C10-binary-ilp-set-packing" r_C10_binary_ilp_set_packing r_C10_binary_ilp_set_packing_factor (ofBoolean NumericRouteProbes.ilp) SetPackingProbes.packingView
  probes "C10-vertex-cover-set-packing" r_C10_vertex_cover_set_packing r_C10_vertex_cover_set_packing_factor (subsetView .cover) SetPackingProbes.packingView
  probes "C10-clique-set-packing" r_C10_clique_set_packing r_C10_clique_set_packing_factor (subsetView .clique) SetPackingProbes.packingView
  probes "C10-subset-sum-vertex-cover" r_C10_subset_sum_vertex_cover r_C10_subset_sum_vertex_cover_factor (ofBoolean NumericRouteProbes.sum) (subsetView .cover)
  probes "C10-subset-sum-independent-set" r_C10_subset_sum_independent_set r_C10_subset_sum_independent_set_factor (ofBoolean NumericRouteProbes.sum) (subsetView .independent)
  probes "C10-subset-sum-clique" r_C10_subset_sum_clique r_C10_subset_sum_clique_factor (ofBoolean NumericRouteProbes.sum) (subsetView .clique)
  probes "C10-subset-sum-set-packing" r_C10_subset_sum_set_packing r_C10_subset_sum_set_packing_factor (ofBoolean NumericRouteProbes.sum) SetPackingProbes.packingView
  probes "C10-knapsack-vertex-cover" r_C10_knapsack_vertex_cover r_C10_knapsack_vertex_cover_factor (ofBoolean NumericRouteProbes.knapsack) (subsetView .cover)
  probes "C10-knapsack-independent-set" r_C10_knapsack_independent_set r_C10_knapsack_independent_set_factor (ofBoolean NumericRouteProbes.knapsack) (subsetView .independent)
  probes "C10-knapsack-clique" r_C10_knapsack_clique r_C10_knapsack_clique_factor (ofBoolean NumericRouteProbes.knapsack) (subsetView .clique)
  probes "C10-knapsack-set-packing" r_C10_knapsack_set_packing r_C10_knapsack_set_packing_factor (ofBoolean NumericRouteProbes.knapsack) SetPackingProbes.packingView
  probes "C10-partition-vertex-cover" r_C10_partition_vertex_cover r_C10_partition_vertex_cover_factor (ofBoolean NumericRouteProbes.partition) (subsetView .cover)
  probes "C10-partition-independent-set" r_C10_partition_independent_set r_C10_partition_independent_set_factor (ofBoolean NumericRouteProbes.partition) (subsetView .independent)
  probes "C10-partition-clique" r_C10_partition_clique r_C10_partition_clique_factor (ofBoolean NumericRouteProbes.partition) (subsetView .clique)
  probes "C10-partition-set-packing" r_C10_partition_set_packing r_C10_partition_set_packing_factor (ofBoolean NumericRouteProbes.partition) SetPackingProbes.packingView
  probes "C10-set-packing-sat" r_C10_set_packing_sat r_C10_set_packing_sat_factor SetPackingProbes.packingView (ofBoolean NumericRouteProbes.sat)
  probes "C10-set-packing-3sat" r_C10_set_packing_3sat r_C10_set_packing_3sat_factor SetPackingProbes.packingView (ofBoolean NumericRouteProbes.three)
  probes "C10-set-packing-vertex-cover" r_C10_set_packing_vertex_cover r_C10_set_packing_vertex_cover_factor SetPackingProbes.packingView (subsetView .cover)
  probes "C10-set-packing-clique" r_C10_set_packing_clique r_C10_set_packing_clique_factor SetPackingProbes.packingView (subsetView .clique)
  probes "C10-set-packing-subset-sum" r_C10_set_packing_subset_sum r_C10_set_packing_subset_sum_factor SetPackingProbes.packingView (ofBoolean NumericRouteProbes.sum)
  probes "C10-set-packing-knapsack" r_C10_set_packing_knapsack r_C10_set_packing_knapsack_factor SetPackingProbes.packingView (ofBoolean NumericRouteProbes.knapsack)
  probes "C10-set-packing-partition" r_C10_set_packing_partition r_C10_set_packing_partition_factor SetPackingProbes.packingView (ofBoolean NumericRouteProbes.partition)
  probes "C10-set-packing-finite-csp" r_C10_set_packing_finite_csp r_C10_set_packing_finite_csp_factor SetPackingProbes.packingView (finiteView [])
  probes "C10-set-packing-binary-csp" r_C10_set_packing_binary_csp r_C10_set_packing_binary_csp_factor SetPackingProbes.packingView (binaryView [])
  probes "C10-set-packing-graph-homomorphism" r_C10_set_packing_graph_homomorphism r_C10_set_packing_graph_homomorphism_factor SetPackingProbes.packingView (mappingView .homomorphism)
  probes "C10-set-packing-subgraph-isomorphism" r_C10_set_packing_subgraph_isomorphism r_C10_set_packing_subgraph_isomorphism_factor SetPackingProbes.packingView (mappingView .subgraph)
  probes "C10-set-packing-induced-subgraph-isomorphism" r_C10_set_packing_induced_subgraph_isomorphism r_C10_set_packing_induced_subgraph_isomorphism_factor SetPackingProbes.packingView (mappingView .induced)
  probes "C10-finite-csp-vertex-cover" r_C10_finite_csp_vertex_cover r_C10_finite_csp_vertex_cover_factor (finiteView finite) (subsetView .cover)
  probes "C10-finite-csp-independent-set" r_C10_finite_csp_independent_set r_C10_finite_csp_independent_set_factor (finiteView finite) (subsetView .independent)
  probes "C10-finite-csp-clique" r_C10_finite_csp_clique r_C10_finite_csp_clique_factor (finiteView finite) (subsetView .clique)
  probes "C10-finite-csp-set-packing" r_C10_finite_csp_set_packing r_C10_finite_csp_set_packing_factor (finiteView finite) SetPackingProbes.packingView
  probes "C10-binary-csp-vertex-cover" r_C10_binary_csp_vertex_cover r_C10_binary_csp_vertex_cover_factor (binaryView binary) (subsetView .cover)
  probes "C10-binary-csp-independent-set" r_C10_binary_csp_independent_set r_C10_binary_csp_independent_set_factor (binaryView binary) (subsetView .independent)
  probes "C10-binary-csp-clique" r_C10_binary_csp_clique r_C10_binary_csp_clique_factor (binaryView binary) (subsetView .clique)
  probes "C10-binary-csp-set-packing" r_C10_binary_csp_set_packing r_C10_binary_csp_set_packing_factor (binaryView binary) SetPackingProbes.packingView
  probes "C10-graph-homomorphism-vertex-cover" r_C10_graph_homomorphism_vertex_cover r_C10_graph_homomorphism_vertex_cover_factor (mappingView .homomorphism) (subsetView .cover)
  probes "C10-graph-homomorphism-independent-set" r_C10_graph_homomorphism_independent_set r_C10_graph_homomorphism_independent_set_factor (mappingView .homomorphism) (subsetView .independent)
  probes "C10-graph-homomorphism-clique" r_C10_graph_homomorphism_clique r_C10_graph_homomorphism_clique_factor (mappingView .homomorphism) (subsetView .clique)
  probes "C10-graph-homomorphism-set-packing" r_C10_graph_homomorphism_set_packing r_C10_graph_homomorphism_set_packing_factor (mappingView .homomorphism) SetPackingProbes.packingView
  probes "C10-subgraph-isomorphism-vertex-cover" r_C10_subgraph_isomorphism_vertex_cover r_C10_subgraph_isomorphism_vertex_cover_factor (mappingView .subgraph) (subsetView .cover)
  probes "C10-subgraph-isomorphism-independent-set" r_C10_subgraph_isomorphism_independent_set r_C10_subgraph_isomorphism_independent_set_factor (mappingView .subgraph) (subsetView .independent)
  probes "C10-subgraph-isomorphism-clique" r_C10_subgraph_isomorphism_clique r_C10_subgraph_isomorphism_clique_factor (mappingView .subgraph) (subsetView .clique)
  probes "C10-subgraph-isomorphism-set-packing" r_C10_subgraph_isomorphism_set_packing r_C10_subgraph_isomorphism_set_packing_factor (mappingView .subgraph) SetPackingProbes.packingView
  probes "C10-induced-subgraph-isomorphism-vertex-cover" r_C10_induced_subgraph_isomorphism_vertex_cover r_C10_induced_subgraph_isomorphism_vertex_cover_factor (mappingView .induced) (subsetView .cover)
  probes "C10-induced-subgraph-isomorphism-independent-set" r_C10_induced_subgraph_isomorphism_independent_set r_C10_induced_subgraph_isomorphism_independent_set_factor (mappingView .induced) (subsetView .independent)
  probes "C10-induced-subgraph-isomorphism-clique" r_C10_induced_subgraph_isomorphism_clique r_C10_induced_subgraph_isomorphism_clique_factor (mappingView .induced) (subsetView .clique)
  probes "C10-induced-subgraph-isomorphism-set-packing" r_C10_induced_subgraph_isomorphism_set_packing r_C10_induced_subgraph_isomorphism_set_packing_factor (mappingView .induced) SetPackingProbes.packingView
