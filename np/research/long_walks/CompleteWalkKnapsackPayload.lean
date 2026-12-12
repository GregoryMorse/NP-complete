import KnapsackDisjoint
import WalkKnapsackPayload
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.CompleteWalkKnapsackPayload
open CompleteWalkRank (Complete pathSource cycleSource)
open KnapsackDisjoint (Layout emit)
open NumericILP (knapsackProblem)
open WalkKnapsackPayload (Models)

def layout (oneBit : Bool) : Layout :=
  if oneBit then ⟨4,6,3,1,1⟩ else ⟨6,4,2,3,1⟩

theorem live (oneBit : Bool) : 0<KnapsackDisjoint.profitChoices (layout oneBit) := by
  cases oneBit <;> decide +kernel

theorem size (oneBit : Bool) : KnapsackDisjoint.size (layout oneBit)=2520 := by
  cases oneBit <;> decide +kernel

def rank (oneBit : Bool) :
    WitnessEquiv (Fin 2520) (Solutions knapsackProblem (emit (layout oneBit))) :=
  (WitnessEquiv.finCast (size oneBit).symm).trans (KnapsackDisjoint.rank _ (live oneBit))

def exact {P : Problem} (oneBit : Bool) (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin 2520)) :
    ParsimoniousReduction P knapsackProblem :=
  ⟨fun _ => emit (layout oneBit),fun p => (source p).trans (rank oneBit)⟩

def pathProblem : Problem where
  Instance := Complete 7
  Witness g := RegisteredLongestPath.problem.Witness (pathSource g)
  valid g w := RegisteredLongestPath.problem.valid (pathSource g) w

def cycleProblem : Problem where
  Instance := Complete 8
  Witness g := SpanningLongestCycle.problem.Witness (cycleSource g)
  valid g w := SpanningLongestCycle.problem.valid (cycleSource g) w

def pathRank (g : pathProblem.Instance) : WitnessEquiv (Solutions pathProblem g) (Fin 2520) :=
  (CompleteWalkRank.pathRank (n:=5) g).trans (WitnessEquiv.finCast (by decide +kernel))

def cycleRank (g : cycleProblem.Instance) : WitnessEquiv (Solutions cycleProblem g) (Fin 2520) :=
  (CompleteWalkRank.cycleRank (n:=5) g).trans (WitnessEquiv.finCast (by decide +kernel))

def pathExact (oneBit : Bool) : ParsimoniousReduction pathProblem knapsackProblem :=
  exact oneBit pathRank

def cycleExact (oneBit : Bool) : ParsimoniousReduction cycleProblem knapsackProblem :=
  exact oneBit cycleRank

def pathStrict (oneBit : Bool) : UniformReduction pathProblem knapsackProblem :=
  RankKnapsack.strict (pathExact oneBit)

def cycleStrict (oneBit : Bool) : UniformReduction cycleProblem knapsackProblem :=
  RankKnapsack.strict (cycleExact oneBit)

def pathDecision : DecisionReduction pathProblem knapsackProblem :=
  RankKnapsack.decision (fun _ => 2520) (fun _ => by decide) pathRank

def cycleDecision : DecisionReduction cycleProblem knapsackProblem :=
  RankKnapsack.decision (fun _ => 2520) (fun _ => by decide) cycleRank

theorem count_exact (oneBit : Bool) : Models (emit (layout oneBit))=2520 :=
  WalkKnapsackPayload.models_of_equiv _ _ (rank oneBit)

theorem count_strict (oneBit : Bool) : Models (RankKnapsack.freeItem (emit (layout oneBit)))=5040 :=
  WalkKnapsackPayload.models_of_equiv _ _
    (((WitnessEquiv.finProduct 2520 2 (by decide)).symm.trans
      ((rank oneBit).product (WitnessEquiv.refl (Fin 2)))).trans (RankKnapsack.freeCode _))

theorem exact_vector : RankKnapsack.vector (emit (layout false))=[12,1,1,2,1,27] := by decide +kernel

theorem strict_vector :
    RankKnapsack.vector (RankKnapsack.freeItem (emit (layout false)))=[13,1,1,2,1,29] := by decide +kernel

theorem oneBit_vector : RankKnapsack.vector (emit (layout true))=[13,1,1,1,1,28] := by decide +kernel

theorem strict_oneBit_vector :
    RankKnapsack.vector (RankKnapsack.freeItem (emit (layout true)))=[14,1,1,1,1,30] := by decide +kernel

theorem decision_vector : RankKnapsack.vector (RankKnapsack.emit 1)=[0,1,1,1,1,2] := by decide +kernel

end NPFormal.CompleteWalkKnapsackPayload
