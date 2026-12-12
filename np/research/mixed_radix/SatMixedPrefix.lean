import SatMixedPartitionBoundaries
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatMixedPrefix
open SatMixedRoutes

/-- The proof applies to the actual emitted clause tape of any exact prefix. -/
def through {P Q : Problem} (head : ParsimoniousReduction P satProblem)
    (tail : Recipe → ParsimoniousReduction satProblem Q) (r : Recipe) :
    ParsimoniousReduction P Q :=
  head.trans (tail r)

def forgetWidth : ParsimoniousReduction NumericRoutes.threeSatProblem satProblem :=
  ⟨Subtype.val,fun _ => WitnessEquiv.refl _⟩

theorem sum_after {P : Problem} (head : ParsimoniousReduction P satProblem) (p : P.Instance) :
    FiniteRouteFrontier.weak sumMetrics ((through head subsetSum .mixed).map p)
      ((through head subsetSum .uniform).map p)=true :=
  sum_order (head.map p)

theorem sack_after {P : Problem} (head : ParsimoniousReduction P satProblem) (p : P.Instance) :
    FiniteRouteFrontier.weak sackMetrics ((through head toKnapsack .mixed).map p)
      ((through head toKnapsack .uniform).map p)=true :=
  sack_order (head.map p)

theorem partition_after {P : Problem} (head : ParsimoniousReduction P satProblem) (p : P.Instance) :
    FiniteRouteFrontier.weak partMetrics ((through head toPartition .mixed).map p)
      ((through head toPartition .uniform).map p)=true :=
  SatMixedPartitionBoundaries.partition_order_all (head.map p)

theorem frontier_spec {P Q : Problem} (head : ParsimoniousReduction P satProblem)
    (metrics : List (Q.Instance → Nat)) (tail : Recipe → ParsimoniousReduction satProblem Q)
    (p : P.Instance) (r : Recipe) :
    r ∈ frontier metrics tail (head.map p) ↔
      ∀ a, FiniteRouteFrontier.strict metrics ((through head tail a).map p) ((through head tail r).map p)=false :=
  SatMixedRoutes.frontier_spec metrics tail (head.map p) r

def rawAfter {P : Problem} (head : ParsimoniousReduction P satProblem) :
    UniformReduction P PartitionOrientation.problem :=
  head.toUniform.trans rawPartition

theorem raw_divisor {P : Problem} (head : ParsimoniousReduction P satProblem) (p : P.Instance) :
    (rawAfter head).factor p=if ((rawAfter head).map p).n=0 then 1 else 2 := by
  have f := raw_factor (head.map p)
  change 1*rawPartition.factor (head.map p)=_
  rw [Nat.one_mul]
  exact f

end NPFormal.SatMixedPrefix
