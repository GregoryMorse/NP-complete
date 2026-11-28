import NPFormal.Numeric.RegisteredNumericRoutes
import NPFormal.Testing.NumericRouteProbes
open Lean NPFormal.RegisteredNumericRoutes NPFormal.NumericRouteProbes
def main : IO Unit := IO.println (toJson (List.flatten [
  probes "C10-sat-knapsack" r_C10_sat_knapsack r_C10_sat_knapsack_factor sat knapsack,
  probes "C10-sat-partition" r_C10_sat_partition r_C10_sat_partition_factor sat partition,
  probes "C10-3sat-knapsack" r_C10_3sat_knapsack r_C10_3sat_knapsack_factor three knapsack,
  probes "C10-3sat-partition" r_C10_3sat_partition r_C10_3sat_partition_factor three partition,
  probes "C10-binary-ilp-subset-sum" r_C10_binary_ilp_subset_sum r_C10_binary_ilp_subset_sum_factor ilp sum,
  probes "C10-binary-ilp-knapsack" r_C10_binary_ilp_knapsack r_C10_binary_ilp_knapsack_factor ilp knapsack,
  probes "C10-binary-ilp-partition" r_C10_binary_ilp_partition r_C10_binary_ilp_partition_factor ilp partition,
  probes "C10-subset-sum-sat" r_C10_subset_sum_sat r_C10_subset_sum_sat_factor sum sat,
  probes "C10-subset-sum-3sat" r_C10_subset_sum_3sat r_C10_subset_sum_3sat_factor sum three,
  probes "C10-knapsack-sat" r_C10_knapsack_sat r_C10_knapsack_sat_factor knapsack sat,
  probes "C10-knapsack-3sat" r_C10_knapsack_3sat r_C10_knapsack_3sat_factor knapsack three,
  probes "C10-knapsack-subset-sum" r_C10_knapsack_subset_sum r_C10_knapsack_subset_sum_factor knapsack sum,
  probes "C10-knapsack-partition" r_C10_knapsack_partition r_C10_knapsack_partition_factor knapsack partition,
  probes "C10-partition-sat" r_C10_partition_sat r_C10_partition_sat_factor partition sat,
  probes "C10-partition-3sat" r_C10_partition_3sat r_C10_partition_3sat_factor partition three,
  probes "C10-partition-binary-ilp" r_C10_partition_binary_ilp r_C10_partition_binary_ilp_factor partition ilp,
  probes "C10-partition-knapsack" r_C10_partition_knapsack r_C10_partition_knapsack_factor partition knapsack
])).compress
