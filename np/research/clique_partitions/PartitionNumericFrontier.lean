import PartitionOneHotCNF
import FiniteRouteFrontier
import MemoizedPartition
import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionNumericFrontier
open CliquePartitionWords (Instance problem)
open NumericILP (sumProblem knapsackProblem SumInstance KnapsackInstance)

/-- Every registered CP04 SAT prefix, and the exact width-three detour
    after each unrestricted prefix. -/
inductive Recipe where
  | direct | compact | binary | compactThree | binaryThree
  | directChain | compactChain | binaryChain

def recipes : List Recipe :=
  [.direct,.compact,.binary,.compactThree,.binaryThree,.directChain,.compactChain,.binaryChain]

theorem recipes_complete (r : Recipe) : r ∈ recipes := by cases r <;> simp [recipes]

def oneHotSAT (compact : Bool) : ParsimoniousReduction problem satProblem where
  map p := (PartitionOneHotCNF.build p false compact).target
  witnesses p := (PartitionOneHotCNF.build p false compact).witnesses

def oneHotThree : ParsimoniousReduction problem NumericRoutes.threeSatProblem where
  map p :=
    let b := PartitionOneHotCNF.build p true true
    ⟨b.target,b.width rfl⟩
  witnesses p := (PartitionOneHotCNF.build p true true).witnesses

def forgetWidth : ParsimoniousReduction NumericRoutes.threeSatProblem satProblem :=
  ⟨Subtype.val,fun _ => WitnessEquiv.refl _⟩

theorem same_sum_suffix :
    forgetWidth.trans SatSubsetSum.reduction = NumericRoutes.threeSatToSum := rfl

def cnfPrefix : Recipe → ParsimoniousReduction problem satProblem
  | .direct => oneHotSAT false
  | .compact => oneHotSAT true
  | .binary => PartitionBinaryCNF.sat
  | .compactThree => oneHotThree.trans forgetWidth
  | .binaryThree => PartitionBinaryCNF.three.trans forgetWidth
  | .directChain => (oneHotSAT false).trans (TypedCNF.exactPrefix.trans forgetWidth)
  | .compactChain => (oneHotSAT true).trans (TypedCNF.exactPrefix.trans forgetWidth)
  | .binaryChain => PartitionBinaryCNF.sat.trans (TypedCNF.exactPrefix.trans forgetWidth)

/-- Reuse the canonical coefficient expressions and share their values across
    numeric suffixes. -/
def cachedSum (p : CNF) : SumInstance :=
  MemoizedPartition.pack (SatSubsetSum.itemValue p ∘ (SatSubsetSum.itemIndex p).decode) (SatSubsetSum.target p)

theorem cached_sum_eq (p : CNF) : cachedSum p=SatSubsetSum.output p :=
  MemoizedPartition.pack_eq _ _

def sumSuffix : ParsimoniousReduction satProblem sumProblem where
  map := cachedSum
  witnesses p :=
    (cached_sum_eq p).symm ▸ SatSubsetSum.witnesses p

def subsetSum (r : Recipe) : ParsimoniousReduction problem sumProblem :=
  (cnfPrefix r).trans sumSuffix

theorem subset_sum_items (p : Instance) (r : Recipe) :
    ((subsetSum r).map p).n=SatSubsetSum.size ((cnfPrefix r).map p) :=
  congrArg SumInstance.n (cached_sum_eq ((cnfPrefix r).map p))

def knapsack (r : Recipe) : ParsimoniousReduction problem knapsackProblem :=
  (subsetSum r).trans NumericILP.sumToKnapsackReduction

def partition (r : Recipe) : ParsimoniousReduction problem PartitionSum.problem :=
  (subsetSum r).trans MemoizedPartition.reduction

def sumMetrics : List (SumInstance → Nat) :=
  [fun p => p.n,fun p => p.itemBits,fun p => p.targetBits,SumFields.payload]

def sackMetrics : List (KnapsackInstance → Nat) :=
  [fun p => p.n,fun p => p.weightBits,fun p => p.profitBits,fun p => p.capacityBits,fun p => p.goalBits,
    fun p => p.n*(p.weightBits+p.profitBits)+p.capacityBits+p.goalBits]

def partMetrics : List (PartitionSum.Instance → Nat) :=
  [fun p => p.n,fun p => p.itemBits,PartitionForward.payload]

def frontier {Q : Problem} (metrics : List (Q.Instance → Nat))
    (route : Recipe → ParsimoniousReduction problem Q) (p : Instance) : List Recipe :=
  let completed := recipes.map (fun r => (r,(route r).map p))
  (FiniteRouteFrontier.after metrics Prod.snd completed).map Prod.fst

theorem frontier_eq {Q : Problem} (metrics : List (Q.Instance → Nat))
    (route : Recipe → ParsimoniousReduction problem Q) (p : Instance) :
    frontier metrics route p = FiniteRouteFrontier.after metrics (fun r => (route r).map p) recipes := by
  simp [frontier,FiniteRouteFrontier.after,FiniteRouteFrontier.frontier,FiniteRouteFrontier.strict,
    FiniteRouteFrontier.weak,List.filter_map,List.map_map,List.any_map,Function.comp_def]

theorem frontier_nondominated {Q : Problem} (metrics : List (Q.Instance → Nat))
    (route : Recipe → ParsimoniousReduction problem Q) (p : Instance) (r : Recipe) :
    r ∈ frontier metrics route p ↔
      ∀ a, FiniteRouteFrontier.strict metrics ((route a).map p) ((route r).map p)=false := by
  rw [frontier_eq,FiniteRouteFrontier.after_nondominated]
  exact ⟨fun h a => h.2 a (recipes_complete a),fun h => ⟨recipes_complete r,fun a _ => h a⟩⟩

theorem frontier_covers {Q : Problem} (metrics : List (Q.Instance → Nat))
    (route : Recipe → ParsimoniousReduction problem Q) (p : Instance) (r : Recipe) :
    ∃ a ∈ frontier metrics route p, FiniteRouteFrontier.weak metrics ((route a).map p) ((route r).map p)=true := by
  rw [frontier_eq]
  exact FiniteRouteFrontier.after_covers metrics (fun a => (route a).map p) recipes r (recipes_complete r)

theorem decision {Q : Problem} (route : Recipe → ParsimoniousReduction problem Q)
    (p : Instance) (r : Recipe) : Nonempty (Solutions problem p) ↔ Nonempty (Solutions Q ((route r).map p)) :=
  (route r).preserves_decision p

/-- The raw orientation counts are a second witness contract on the same tapes. -/
def rawPartition (r : Recipe) : UniformReduction problem PartitionOrientation.problem where
  map := (partition r).map
  factor p := PartitionOrientation.factor ((partition r).map p).n
  positive p := PartitionOrientation.factor_positive ((partition r).map p).n
  witnesses p :=
    (PartitionOrientation.witnesses ((partition r).map p).items).symm.trans
      (((partition r).witnesses p).symm.product (WitnessEquiv.refl _))

theorem raw_divisor (r : Recipe) (p : Instance) :
    (rawPartition r).factor p=if ((partition r).map p).n=0 then 1 else 2 := rfl

end NPFormal.PartitionNumericFrontier
