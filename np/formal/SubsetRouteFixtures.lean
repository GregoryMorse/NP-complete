import NPFormal.GraphSubset.RegisteredSubsetRoutes
import NPFormal.Testing.CSPRouteProbes
open Lean NPFormal NPFormal.RegisteredSubsetRoutes NPFormal.CSPRouteProbes
def main : IO Unit := do
  probes "C10-vertex-cover-subset-sum" r_C10_vertex_cover_subset_sum r_C10_vertex_cover_subset_sum_factor (subsetView .cover) (ofBoolean NumericRouteProbes.sum)
  probes "C10-vertex-cover-knapsack" r_C10_vertex_cover_knapsack r_C10_vertex_cover_knapsack_factor (subsetView .cover) (ofBoolean NumericRouteProbes.knapsack)
  probes "C10-vertex-cover-partition" r_C10_vertex_cover_partition r_C10_vertex_cover_partition_factor (subsetView .cover) (ofBoolean NumericRouteProbes.partition)
  probes "C10-vertex-cover-finite-csp" r_C10_vertex_cover_finite_csp r_C10_vertex_cover_finite_csp_factor (subsetView .cover) (finiteView [])
  probes "C10-vertex-cover-binary-csp" r_C10_vertex_cover_binary_csp r_C10_vertex_cover_binary_csp_factor (subsetView .cover) (binaryView [])
  probes "C10-independent-set-subset-sum" r_C10_independent_set_subset_sum r_C10_independent_set_subset_sum_factor (subsetView .independent) (ofBoolean NumericRouteProbes.sum)
  probes "C10-independent-set-knapsack" r_C10_independent_set_knapsack r_C10_independent_set_knapsack_factor (subsetView .independent) (ofBoolean NumericRouteProbes.knapsack)
  probes "C10-independent-set-partition" r_C10_independent_set_partition r_C10_independent_set_partition_factor (subsetView .independent) (ofBoolean NumericRouteProbes.partition)
  probes "C10-independent-set-finite-csp" r_C10_independent_set_finite_csp r_C10_independent_set_finite_csp_factor (subsetView .independent) (finiteView [])
  probes "C10-independent-set-binary-csp" r_C10_independent_set_binary_csp r_C10_independent_set_binary_csp_factor (subsetView .independent) (binaryView [])
  probes "C10-clique-subset-sum" r_C10_clique_subset_sum r_C10_clique_subset_sum_factor (subsetView .clique) (ofBoolean NumericRouteProbes.sum)
  probes "C10-clique-knapsack" r_C10_clique_knapsack r_C10_clique_knapsack_factor (subsetView .clique) (ofBoolean NumericRouteProbes.knapsack)
  probes "C10-clique-partition" r_C10_clique_partition r_C10_clique_partition_factor (subsetView .clique) (ofBoolean NumericRouteProbes.partition)
  probes "C10-clique-finite-csp" r_C10_clique_finite_csp r_C10_clique_finite_csp_factor (subsetView .clique) (finiteView [])
  probes "C10-clique-binary-csp" r_C10_clique_binary_csp r_C10_clique_binary_csp_factor (subsetView .clique) (binaryView [])
