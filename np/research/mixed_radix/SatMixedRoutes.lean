import SatMixedPartition
import FiniteRouteFrontier
import MemoizedPartition
import NPFormal.Numeric.NumericRoutes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatMixedRoutes
open NumericILP (sumProblem knapsackProblem SumInstance KnapsackInstance sumTruth knapsackTruth)

def three : ParsimoniousReduction NumericRoutes.threeSatProblem sumProblem where
  map p := SatMixedSum.reduction.map p.val
  witnesses p := SatMixedSum.reduction.witnesses p.val

def knapsack : ParsimoniousReduction satProblem knapsackProblem :=
  SatMixedSum.reduction.trans NumericILP.sumToKnapsackReduction

def partition : ParsimoniousReduction satProblem PartitionSum.problem :=
  SatMixedSum.reduction.trans PartitionPolicy.reduction

def rawPartition : UniformReduction satProblem PartitionOrientation.problem :=
  SatMixedSum.reduction.toUniform.trans PartitionPolicy.rawReduction

theorem sum_count (p : CNF) :
    CountCubes.count (sumTruth (SatMixedSum.reduction.map p))=CountCubes.count (SatSubsetSum.satTruth p) := by
  let source := (WitnessEquiv.refl (Fin p.n → Bool)).restrict
    (fun w => SatSubsetSum.satTruth p w=true) (fun w => p.Satisfied w)
    (fun w => (PalomarBridge.satisfied_iff_all p w).symm)
  let inputs := FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (SatSubsetSum.satTruth p)
  exact (PartitionCore.count_of_equiv (sumTruth (SatMixedSum.reduction.map p))
    (source.trans (SatMixedSum.reduction.witnesses p)) inputs).trans
    (FiniteModels.filterEnumeration_length _ _)

theorem partition_count (p : CNF) :
    CountCubes.count (PartitionCore.truth (partition.map p).items)=CountCubes.count (SatSubsetSum.satTruth p) :=
  (PartitionPolicy.count_eq (SatMixedSum.reduction.map p)).trans (sum_count p)

theorem knapsack_count (p : CNF) :
    CountCubes.count (knapsackTruth (knapsack.map p))=CountCubes.count (SatSubsetSum.satTruth p) :=
  (NumericILP.sumToKnapsack_count (SatMixedSum.reduction.map p)).trans (sum_count p)

theorem raw_factor (p : CNF) :
    rawPartition.factor p=if (partition.map p).n=0 then 1 else 2 := by
  change 1*PartitionOrientation.factor (partition.map p).n=_
  rw [Nat.one_mul]
  rfl

theorem raw_division (p : CNF) :
    CountCubes.count (PartitionCore.raw (rawPartition.map p).items)/rawPartition.factor p=
      CountCubes.count (SatSubsetSum.satTruth p) := by
  change CountCubes.count (PartitionCore.raw (partition.map p).items)/
    (1*PartitionOrientation.factor (partition.map p).n)=_
  rw [Nat.one_mul]
  exact (PartitionPolicy.raw_division (SatMixedSum.reduction.map p)).trans (sum_count p)

theorem parameters (p : CNF) :
    let s := SatMixedSum.reduction.map p
    s.n=p.n*2+(p.clauses.map (fun row => PositionalDigits.slackBits row.length)).sum ∧
      s.target=SatMixedSum.target p ∧
      s.itemBits=BinaryWidths.width (UnsignedFields.maximum (SumNormalize.itemData (SatMixedSum.output p))) ∧
      s.targetBits=BinaryWidths.width (SatMixedSum.target p) ∧
      SumFields.payload s=s.n*s.itemBits+s.targetBits := by
  exact ⟨SatMixedSum.size_formula p,rfl,(SumFields.parameters _
    (SatMixedSum.target p)).2.2.2.1,rfl,rfl⟩

theorem polynomial_payload (p : CNF) :
    SumFields.payload (SatMixedSum.reduction.map p) ≤
      (p.n*2+SatSubsetSum.m p*SatDigitWitnesses.width p+1) *
        max 1 ((SatDigitWitnesses.width p+2)*(SatSubsetSum.m p+p.n)) :=
  Nat.le_trans (SatMixedSumBounds.payload_le p) (SatSubsetSum.polynomial_payload p)

inductive Recipe where
  | uniform | mixed

def recipes : List Recipe := [.uniform,.mixed]

def uniformSum : ParsimoniousReduction satProblem sumProblem where
  map p := CachedNumeric.sum (SatSubsetSum.output p)
  witnesses p := (SatSubsetSum.witnesses p).trans (CachedNumeric.sumWitnesses (SatSubsetSum.output p))

def subsetSum : Recipe → ParsimoniousReduction satProblem sumProblem
  | .uniform => uniformSum
  | .mixed => SatMixedSum.reduction

def toKnapsack (r : Recipe) : ParsimoniousReduction satProblem knapsackProblem :=
  (subsetSum r).trans NumericILP.sumToKnapsackReduction

def toPartition (r : Recipe) : ParsimoniousReduction satProblem PartitionSum.problem :=
  (subsetSum r).trans MemoizedPartition.reduction

theorem partition_map (r : Recipe) (p : CNF) :
    (toPartition r).map p=PartitionPolicy.output ((subsetSum r).map p) :=
  MemoizedPartition.output_eq _

def rawRoute (r : Recipe) : UniformReduction satProblem PartitionOrientation.problem where
  map := (toPartition r).map
  factor p := PartitionOrientation.factor ((toPartition r).map p).n
  positive p := PartitionOrientation.factor_positive ((toPartition r).map p).n
  witnesses p :=
    (PartitionOrientation.witnesses ((toPartition r).map p).items).symm.trans
      (((toPartition r).witnesses p).symm.product (WitnessEquiv.refl _))

def sumMetrics : List (SumInstance → Nat) :=
  [fun p => p.n,fun p => p.itemBits,fun p => p.targetBits,SumFields.payload]

def sackMetrics : List (KnapsackInstance → Nat) :=
  [fun p => p.n,fun p => p.weightBits,fun p => p.profitBits,fun p => p.capacityBits,fun p => p.goalBits,
    fun p => p.n*(p.weightBits+p.profitBits)+p.capacityBits+p.goalBits]

def partMetrics : List (PartitionSum.Instance → Nat) :=
  [fun p => p.n,fun p => p.itemBits,PartitionForward.payload]

def frontier {Q : Problem} (metrics : List (Q.Instance → Nat))
    (produce : Recipe → ParsimoniousReduction satProblem Q) (p : CNF) : List Recipe :=
  let completed := recipes.map (fun r => (r,(produce r).map p))
  (FiniteRouteFrontier.after metrics Prod.snd completed).map Prod.fst

theorem frontier_eq {Q : Problem} (metrics : List (Q.Instance → Nat))
    (produce : Recipe → ParsimoniousReduction satProblem Q) (p : CNF) :
    frontier metrics produce p=FiniteRouteFrontier.after metrics (fun r => (produce r).map p) recipes := by
  simp [frontier,FiniteRouteFrontier.after,FiniteRouteFrontier.frontier,FiniteRouteFrontier.strict,
    FiniteRouteFrontier.weak,List.filter_map,List.map_map,List.any_map,Function.comp_def]

theorem frontier_spec {Q : Problem} (metrics : List (Q.Instance → Nat))
    (produce : Recipe → ParsimoniousReduction satProblem Q) (p : CNF) (r : Recipe) :
    r ∈ frontier metrics produce p ↔
      ∀ a, FiniteRouteFrontier.strict metrics ((produce a).map p) ((produce r).map p)=false := by
  have covered (x : Recipe) : x∈recipes := by cases x <;> simp [recipes]
  rw [frontier_eq,FiniteRouteFrontier.after_nondominated]
  exact ⟨fun h a => h.2 a (covered a),fun h => ⟨covered r,fun a _ => h a⟩⟩

theorem frontier_covers {Q : Problem} (metrics : List (Q.Instance → Nat))
    (produce : Recipe → ParsimoniousReduction satProblem Q) (p : CNF) (r : Recipe) :
    ∃ choice ∈ frontier metrics produce p,
      FiniteRouteFrontier.weak metrics ((produce choice).map p) ((produce r).map p)=true := by
  rw [frontier_eq]
  exact FiniteRouteFrontier.after_covers metrics (fun a => (produce a).map p) recipes r
    (by cases r <;> simp [recipes])

theorem sum_order (p : CNF) :
    FiniteRouteFrontier.weak sumMetrics ((subsetSum .mixed).map p) ((subsetSum .uniform).map p)=true := by
  have a := SatMixedSumBounds.size_le p
  have b := (SatMixedSumBounds.fields_le p).1
  have c := (SatMixedSumBounds.fields_le p).2
  have d := SatMixedSumBounds.payload_le p
  simp [FiniteRouteFrontier.weak,sumMetrics]
  exact ⟨a,b,c,d⟩

theorem sack_order (p : CNF) :
    FiniteRouteFrontier.weak sackMetrics ((toKnapsack .mixed).map p) ((toKnapsack .uniform).map p)=true := by
  let a := SatMixedSum.output p
  let b := SatSubsetSum.output p
  have n : a.n≤b.n := SatMixedSumBounds.size_le p
  have widths := SatMixedSumBounds.fields_le p
  have weighted : a.n*(a.itemBits+a.itemBits)≤b.n*(b.itemBits+b.itemBits) :=
    Nat.mul_le_mul n (Nat.add_le_add widths.1 widths.1)
  have payload := Nat.add_le_add (Nat.add_le_add weighted widths.2) widths.2
  simp only [FiniteRouteFrontier.weak,sackMetrics,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,
    decide_eq_true_eq]
  exact ⟨n,widths.1,widths.1,widths.2,widths.2,payload⟩

theorem cached_sum_eq (s : SumInstance) : CachedNumeric.sum s=s := by
  cases s with
  | mk n items target bA bT posA posT fitA fitT =>
    change NumericILP.SumInstance.mk n (NumericTable.cache items) target bA bT posA posT _ fitT=_
    congr 1
    exact NumericTable.cache_eq _

theorem mix_map (p : CNF) : (subsetSum .mixed).map p=SatMixedSum.output p :=
  cached_sum_eq _

theorem uniform_map (p : CNF) : (subsetSum .uniform).map p=SatSubsetSum.output p :=
  cached_sum_eq _

theorem partition_order (p : CNF) (live : 0<p.n) (clauses : 0<p.clauses.length) :
    FiniteRouteFrontier.weak partMetrics ((toPartition .mixed).map p) ((toPartition .uniform).map p)=true := by
  rw [partition_map,partition_map,mix_map,uniform_map]
  simpa [FiniteRouteFrontier.weak,partMetrics] using SatMixedPartition.partition_dominance p live clauses

end NPFormal.SatMixedRoutes
