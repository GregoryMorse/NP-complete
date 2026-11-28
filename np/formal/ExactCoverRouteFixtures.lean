import NPFormal.ExactCover.RegisteredExactCoverRoutes
import NPFormal.Testing.CSPRouteProbes
import NPFormal.Testing.SetPackingProbes
import NPFormal.Testing.ExactCoverRouteProbes
open Lean NPFormal NPFormal.RegisteredExactCoverRoutes NPFormal.CSPRouteProbes
def main : IO Unit := do
  let finite ← IO.ofExcept finiteSamples
  let binary ← IO.ofExcept binarySamples
  probes "C10-sat-exact-cover" r_C10_sat_exact_cover r_C10_sat_exact_cover_factor (ofBoolean NumericRouteProbes.sat) ExactCoverRouteProbes.coverView
  probes "C10-directed-hamiltonian-cycle-exact-cover" r_C10_directed_hamiltonian_cycle_exact_cover r_C10_directed_hamiltonian_cycle_exact_cover_factor (ExactCoverRouteProbes.firstSamples 4 (graphView true)) ExactCoverRouteProbes.coverView
  probes "C10-undirected-hamiltonian-cycle-exact-cover" r_C10_undirected_hamiltonian_cycle_exact_cover r_C10_undirected_hamiltonian_cycle_exact_cover_factor (ExactCoverRouteProbes.firstSamples 4 (graphView false)) ExactCoverRouteProbes.coverView
  probes "C10-binary-ilp-exact-cover" r_C10_binary_ilp_exact_cover r_C10_binary_ilp_exact_cover_factor (ofBoolean NumericRouteProbes.ilp) ExactCoverRouteProbes.coverView
  probes "C10-vertex-cover-exact-cover" r_C10_vertex_cover_exact_cover r_C10_vertex_cover_exact_cover_factor (ExactCoverRouteProbes.firstSamples 4 (subsetView .cover)) ExactCoverRouteProbes.coverView
  probes "C10-independent-set-exact-cover" r_C10_independent_set_exact_cover r_C10_independent_set_exact_cover_factor (ExactCoverRouteProbes.firstSamples 4 (subsetView .independent)) ExactCoverRouteProbes.coverView
  probes "C10-clique-exact-cover" r_C10_clique_exact_cover r_C10_clique_exact_cover_factor (ExactCoverRouteProbes.firstSamples 4 (subsetView .clique)) ExactCoverRouteProbes.coverView
  probes "C10-exact-cover-vertex-cover" r_C10_exact_cover_vertex_cover r_C10_exact_cover_vertex_cover_factor ExactCoverRouteProbes.coverView (subsetView .cover)
  probes "C10-exact-cover-independent-set" r_C10_exact_cover_independent_set r_C10_exact_cover_independent_set_factor ExactCoverRouteProbes.coverView (subsetView .independent)
  probes "C10-exact-cover-clique" r_C10_exact_cover_clique r_C10_exact_cover_clique_factor ExactCoverRouteProbes.coverView (subsetView .clique)
  probes "C10-exact-cover-subset-sum" r_C10_exact_cover_subset_sum r_C10_exact_cover_subset_sum_factor ExactCoverRouteProbes.coverView (ofBoolean NumericRouteProbes.sum)
  probes "C10-exact-cover-knapsack" r_C10_exact_cover_knapsack r_C10_exact_cover_knapsack_factor ExactCoverRouteProbes.coverView (ofBoolean NumericRouteProbes.knapsack)
  probes "C10-exact-cover-partition" r_C10_exact_cover_partition r_C10_exact_cover_partition_factor ExactCoverRouteProbes.coverView (ofBoolean NumericRouteProbes.partition)
  probes "C10-exact-cover-set-packing" r_C10_exact_cover_set_packing r_C10_exact_cover_set_packing_factor ExactCoverRouteProbes.coverView SetPackingProbes.packingView
  probes "C10-exact-cover-finite-csp" r_C10_exact_cover_finite_csp r_C10_exact_cover_finite_csp_factor ExactCoverRouteProbes.coverView (finiteView [])
  probes "C10-exact-cover-binary-csp" r_C10_exact_cover_binary_csp r_C10_exact_cover_binary_csp_factor ExactCoverRouteProbes.coverView (binaryView [])
  probes "C10-exact-cover-graph-homomorphism" r_C10_exact_cover_graph_homomorphism r_C10_exact_cover_graph_homomorphism_factor ExactCoverRouteProbes.coverView (mappingView .homomorphism)
  probes "C10-exact-cover-subgraph-isomorphism" r_C10_exact_cover_subgraph_isomorphism r_C10_exact_cover_subgraph_isomorphism_factor ExactCoverRouteProbes.coverView (mappingView .subgraph)
  probes "C10-exact-cover-induced-subgraph-isomorphism" r_C10_exact_cover_induced_subgraph_isomorphism r_C10_exact_cover_induced_subgraph_isomorphism_factor ExactCoverRouteProbes.coverView (mappingView .induced)
  probes "C10-subset-sum-exact-cover" r_C10_subset_sum_exact_cover r_C10_subset_sum_exact_cover_factor (ofBoolean NumericRouteProbes.sum) ExactCoverRouteProbes.coverView
  probes "C10-knapsack-exact-cover" r_C10_knapsack_exact_cover r_C10_knapsack_exact_cover_factor (ofBoolean NumericRouteProbes.knapsack) ExactCoverRouteProbes.coverView
  probes "C10-partition-exact-cover" r_C10_partition_exact_cover r_C10_partition_exact_cover_factor (ExactCoverRouteProbes.firstSamples 2 (ofBoolean NumericRouteProbes.partition)) ExactCoverRouteProbes.coverView
  probes "C10-set-packing-exact-cover" r_C10_set_packing_exact_cover r_C10_set_packing_exact_cover_factor (ExactCoverRouteProbes.firstSamples 2 SetPackingProbes.packingView) ExactCoverRouteProbes.coverView
  probes "C10-finite-csp-exact-cover" r_C10_finite_csp_exact_cover r_C10_finite_csp_exact_cover_factor (finiteView finite) ExactCoverRouteProbes.coverView
  probes "C10-binary-csp-exact-cover" r_C10_binary_csp_exact_cover r_C10_binary_csp_exact_cover_factor (binaryView binary) ExactCoverRouteProbes.coverView
  probes "C10-graph-homomorphism-exact-cover" r_C10_graph_homomorphism_exact_cover r_C10_graph_homomorphism_exact_cover_factor (ExactCoverRouteProbes.firstSamples 3 (mappingView .homomorphism)) ExactCoverRouteProbes.coverView
  probes "C10-subgraph-isomorphism-exact-cover" r_C10_subgraph_isomorphism_exact_cover r_C10_subgraph_isomorphism_exact_cover_factor (ExactCoverRouteProbes.firstSamples 3 (mappingView .subgraph)) ExactCoverRouteProbes.coverView
  probes "C10-induced-subgraph-isomorphism-exact-cover" r_C10_induced_subgraph_isomorphism_exact_cover r_C10_induced_subgraph_isomorphism_exact_cover_factor (ExactCoverRouteProbes.firstSamples 3 (mappingView .induced)) ExactCoverRouteProbes.coverView
