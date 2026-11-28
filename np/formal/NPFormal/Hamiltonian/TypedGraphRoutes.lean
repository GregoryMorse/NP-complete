import NPFormal.TypedCNF
import NPFormal.Hamiltonian.PathCycleConstants
import NPFormal.HamiltonianVariants
import NPFormal.Numeric.CachedNumeric
import NPFormal.Numeric.PositivePartitionCodec
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.TypedGraphRoutes
open ReductionRoute NumericRoutes

/-- The H01 layouts and the numeric reductions share the same width-bounded
    SAT instance, after re-indexing the emitted finite variable identifiers. -/
def cycleThree : ParsimoniousReduction HamiltonianEncoding.problem threeSatProblem :=
  HamiltonianEncoding.reduction.trans TypedCNF.exactPrefix

def cycleProblem (directed : Bool) : Problem where
  Instance := {g : HamiltonianEncoding.Instance // g.directed=directed}
  Witness g := HamiltonianEncoding.problem.Witness g.val
  valid g := HamiltonianEncoding.problem.valid g.val

def directedness (directed : Bool) : ParsimoniousReduction (cycleProblem directed) HamiltonianEncoding.problem where
  map := Subtype.val
  witnesses _ := WitnessEquiv.refl _

def cycleThreeOf (directed : Bool) : ParsimoniousReduction (cycleProblem directed) threeSatProblem :=
  (directedness directed).trans cycleThree

def traversalThree (root : Bool) : UniformReduction HamiltonianVariants.problem threeSatProblem :=
  (HamiltonianVariants.reduction root).trans TypedCNF.exactPrefix.toUniform

def cycleDecision : DecisionReduction HamiltonianEncoding.problem threeSatProblem where
  map g := TypedCNF.decisionPrefix.map (HamiltonianEncoding.output g)
  correct g := (HamiltonianEncoding.reduction.toDecision.correct g).trans
    (TypedCNF.decisionPrefix.correct (HamiltonianEncoding.output g))

theorem cycle_three_rows (g : HamiltonianEncoding.Instance) :
    PalomarBridge.formula (cycleThree.map g).val=(HamiltonianEncoding.threeReduction.map g).2 :=
  TypedCNF.formula_round_trip _ _ _

theorem traversal_three_rows (root : Bool) (g : HamiltonianVariants.Instance) :
    PalomarBridge.formula ((traversalThree root).map g).val=((HamiltonianVariants.threeReduction root).map g).2 :=
  TypedCNF.formula_round_trip _ _ _

theorem traversal_three_factor (root : Bool) (g : HamiltonianVariants.Instance) :
    (traversalThree root).factor g=HamiltonianVariants.factor root g := by
  change HamiltonianVariants.factor root g*1=_
  simp

private theorem materialized_sum_eq (p : NumericILP.SumInstance) : CachedNumeric.sum p=p := by
  cases p with
  | mk n items target itemBits targetBits itemPositive targetPositive itemFits targetFits =>
    change (⟨n,NumericTable.cache items,target,itemBits,targetBits,itemPositive,targetPositive,
      (by rw [NumericTable.cache_eq]; exact itemFits),targetFits⟩ : NumericILP.SumInstance)=_
    simp only [NumericTable.cache_eq]

/-- Read the intermediate positional values from a table during the
    Partition constructor. The intermediate instance is extensionally identical. -/
def bufferedPartition : ParsimoniousReduction NumericILP.sumProblem PartitionSum.problem where
  map p := PositivePartitionCodec.reduction.map (CachedNumeric.sum p)
  witnesses p := (CachedNumeric.sumWitnesses p).trans (PositivePartitionCodec.witnesses (CachedNumeric.sum p))

theorem buffered_partition_map (p : NumericILP.SumInstance) :
    bufferedPartition.map p=PartitionPolicy.reduction.map p := by
  change PositivePartitionCodec.reduction.map (CachedNumeric.sum p)=PartitionPolicy.output p
  rw [PositivePartitionCodec.map_eq,materialized_sum_eq]

def cycleSum : Route HamiltonianEncoding.problem NumericILP.sumProblem :=
  .cons cycleThree.toUniform (.cons threeSatToSum.toUniform (.identity _))

def traversalSum (root : Bool) : Route HamiltonianVariants.problem NumericILP.sumProblem :=
  .cons (traversalThree root) (.cons threeSatToSum.toUniform (.identity _))

def pathSum : Route PathCycleSemantics.problem NumericILP.sumProblem :=
  .cons PathCycleSemantics.reduction.toUniform cycleSum

theorem cycle_sum_factor (g : HamiltonianEncoding.Instance) : (factorTrace cycleSum g).prod=1 := rfl

theorem traversal_sum_factor (root : Bool) (g : HamiltonianVariants.Instance) :
    (factorTrace (traversalSum root) g).prod=HamiltonianVariants.factor root g := by
  change (traversalThree root).factor g*(1*1)=_
  rw [traversal_three_factor]
  simp

theorem path_sum_factor (g : HamiltonianEncoding.Instance) : (factorTrace pathSum g).prod=1 := rfl

def pathSumWitnesses (g : HamiltonianEncoding.Instance) :
    WitnessEquiv (Solutions PathCycleSemantics.problem g) (Solutions NumericILP.sumProblem (evaluate pathSum g)) :=
  exactWitnesses pathSum g (path_sum_factor g)

end NPFormal.TypedGraphRoutes
