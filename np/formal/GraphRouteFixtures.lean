import NPFormal.Hamiltonian.RegisteredGraphRoutes
import NPFormal.Testing.GraphRouteProbes
open Lean NPFormal.RegisteredGraphRoutes NPFormal.GraphRouteProbes NPFormal.NumericRouteProbes
def main : IO Unit := do
  exactProbes "C10-directed-hamiltonian-cycle-subset-sum" true r_C10_directed_hamiltonian_cycle_subset_sum sum
  exactProbes "C10-directed-hamiltonian-cycle-knapsack" true r_C10_directed_hamiltonian_cycle_knapsack knapsack
  exactProbes "C10-directed-hamiltonian-cycle-partition" true r_C10_directed_hamiltonian_cycle_partition partition
  exactProbes "C10-undirected-hamiltonian-cycle-subset-sum" false r_C10_undirected_hamiltonian_cycle_subset_sum sum
  exactProbes "C10-undirected-hamiltonian-cycle-knapsack" false r_C10_undirected_hamiltonian_cycle_knapsack knapsack
  exactProbes "C10-undirected-hamiltonian-cycle-partition" false r_C10_undirected_hamiltonian_cycle_partition partition
  traversalProbes
