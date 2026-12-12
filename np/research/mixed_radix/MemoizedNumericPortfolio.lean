import NumericPrefixPortfolio
import MemoizedPositionalSuffix
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MemoizedNumericPortfolio
open NumericPrefixPortfolio (Suffix)
open SatMixedRoutes (Recipe)

def replaceMap {Q : Problem} (old : Suffix Q)
    (route : Recipe → ParsimoniousReduction satProblem Q)
    (same : ∀ r p, (route r).map p = (old.route r).map p) : Suffix Q where
  route := route
  metrics := old.metrics
  dominates p := by
    change FiniteRouteFrontier.weak old.metrics ((route .mixed).map p) ((route .uniform).map p) = true
    rw [same .mixed p, same .uniform p]
    exact old.dominates p

def subsetSum : Suffix NumericILP.sumProblem :=
  replaceMap NumericPrefixPortfolio.subsetSum MemoizedPositionalSuffix.route MemoizedPositionalSuffix.route_map

def sackRoute (r : Recipe) : ParsimoniousReduction satProblem NumericILP.knapsackProblem :=
  (MemoizedPositionalSuffix.route r).trans NumericILP.sumToKnapsackReduction

theorem sack_eq (r : Recipe) (p : CNF) : (sackRoute r).map p=(SatMixedRoutes.toKnapsack r).map p :=
  congrArg NumericILP.sumToKnapsack (MemoizedPositionalSuffix.route_map r p)

def knapsack : Suffix NumericILP.knapsackProblem :=
  replaceMap NumericPrefixPortfolio.knapsack sackRoute sack_eq

def partRoute (r : Recipe) : ParsimoniousReduction satProblem PartitionSum.problem :=
  (MemoizedPositionalSuffix.route r).trans MemoizedPartition.reduction

theorem part_eq (r : Recipe) (p : CNF) : (partRoute r).map p=(SatMixedRoutes.toPartition r).map p :=
  congrArg MemoizedPartition.reduction.map (MemoizedPositionalSuffix.route_map r p)

def partition : Suffix PartitionSum.problem :=
  replaceMap NumericPrefixPortfolio.partition partRoute part_eq

end NPFormal.MemoizedNumericPortfolio
