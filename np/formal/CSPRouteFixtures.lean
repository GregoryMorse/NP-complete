import NPFormal.CSP.RegisteredCSPRoutes
import NPFormal.Testing.CSPRouteProbes
open Lean NPFormal NPFormal.RegisteredCSPRoutes NPFormal.CSPRouteProbes
def main : IO Unit := do
  let finite ← IO.ofExcept finiteSamples
  let binary ← IO.ofExcept binarySamples
  probes "C10-sat-binary-csp" r_C10_sat_binary_csp r_C10_sat_binary_csp_factor (ofBoolean NumericRouteProbes.sat) (binaryView [])
  probes "C10-3sat-binary-csp" r_C10_3sat_binary_csp r_C10_3sat_binary_csp_factor (ofBoolean NumericRouteProbes.three) (binaryView [])
  probes "C10-directed-hamiltonian-cycle-finite-csp" r_C10_directed_hamiltonian_cycle_finite_csp r_C10_directed_hamiltonian_cycle_finite_csp_factor (graphView true) (finiteView [])
  probes "C10-directed-hamiltonian-cycle-binary-csp" r_C10_directed_hamiltonian_cycle_binary_csp r_C10_directed_hamiltonian_cycle_binary_csp_factor (graphView true) (binaryView [])
  probes "C10-undirected-hamiltonian-cycle-finite-csp" r_C10_undirected_hamiltonian_cycle_finite_csp r_C10_undirected_hamiltonian_cycle_finite_csp_factor (graphView false) (finiteView [])
  probes "C10-undirected-hamiltonian-cycle-binary-csp" r_C10_undirected_hamiltonian_cycle_binary_csp r_C10_undirected_hamiltonian_cycle_binary_csp_factor (graphView false) (binaryView [])
  probes "C10-binary-ilp-finite-csp" r_C10_binary_ilp_finite_csp r_C10_binary_ilp_finite_csp_factor (ofBoolean NumericRouteProbes.ilp) (finiteView [])
  probes "C10-binary-ilp-binary-csp" r_C10_binary_ilp_binary_csp r_C10_binary_ilp_binary_csp_factor (ofBoolean NumericRouteProbes.ilp) (binaryView [])
  probes "C10-subset-sum-finite-csp" r_C10_subset_sum_finite_csp r_C10_subset_sum_finite_csp_factor (ofBoolean NumericRouteProbes.sum) (finiteView [])
  probes "C10-subset-sum-binary-csp" r_C10_subset_sum_binary_csp r_C10_subset_sum_binary_csp_factor (ofBoolean NumericRouteProbes.sum) (binaryView [])
  probes "C10-knapsack-finite-csp" r_C10_knapsack_finite_csp r_C10_knapsack_finite_csp_factor (ofBoolean NumericRouteProbes.knapsack) (finiteView [])
  probes "C10-knapsack-binary-csp" r_C10_knapsack_binary_csp r_C10_knapsack_binary_csp_factor (ofBoolean NumericRouteProbes.knapsack) (binaryView [])
  probes "C10-partition-finite-csp" r_C10_partition_finite_csp r_C10_partition_finite_csp_factor (ofBoolean NumericRouteProbes.partition) (finiteView [])
  probes "C10-partition-binary-csp" r_C10_partition_binary_csp r_C10_partition_binary_csp_factor (ofBoolean NumericRouteProbes.partition) (binaryView [])
  probes "C10-finite-csp-subset-sum" r_C10_finite_csp_subset_sum r_C10_finite_csp_subset_sum_factor (finiteView finite) (ofBoolean NumericRouteProbes.sum)
  probes "C10-finite-csp-knapsack" r_C10_finite_csp_knapsack r_C10_finite_csp_knapsack_factor (finiteView finite) (ofBoolean NumericRouteProbes.knapsack)
  probes "C10-finite-csp-partition" r_C10_finite_csp_partition r_C10_finite_csp_partition_factor (finiteView finite) (ofBoolean NumericRouteProbes.partition)
  probes "C10-binary-csp-subset-sum" r_C10_binary_csp_subset_sum r_C10_binary_csp_subset_sum_factor (binaryView binary) (ofBoolean NumericRouteProbes.sum)
  probes "C10-binary-csp-knapsack" r_C10_binary_csp_knapsack r_C10_binary_csp_knapsack_factor (binaryView binary) (ofBoolean NumericRouteProbes.knapsack)
  probes "C10-binary-csp-partition" r_C10_binary_csp_partition r_C10_binary_csp_partition_factor (binaryView binary) (ofBoolean NumericRouteProbes.partition)
