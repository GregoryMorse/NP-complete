import RankedFifteenFrontier
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CompleteWalkFifteen
open CompleteWalkRank (Complete pathSource cycleSource)
open RankedFifteenBounds (amount)
open NumericRoutes (threeSatProblem)

def pathProblem : Problem where
  Instance := Complete 5
  Witness g := RegisteredLongestPath.problem.Witness (pathSource g)
  valid g w := RegisteredLongestPath.problem.valid (pathSource g) w

def cycleProblem : Problem where
  Instance := Complete 6
  Witness g := SpanningLongestCycle.problem.Witness (cycleSource g)
  valid g w := SpanningLongestCycle.problem.valid (cycleSource g) w

def pathRank (g : pathProblem.Instance) : WitnessEquiv (Solutions pathProblem g) (Fin (amount 2)) :=
  (CompleteWalkRank.pathRank (n:=3) g).trans (WitnessEquiv.finCast (by decide +kernel))

def cycleRank (g : cycleProblem.Instance) : WitnessEquiv (Solutions cycleProblem g) (Fin (amount 2)) :=
  (CompleteWalkRank.cycleRank (n:=3) g).trans (WitnessEquiv.finCast (by decide +kernel))

def pathExact : ParsimoniousReduction pathProblem threeSatProblem :=
  RankedFifteenCNF.exact (fun _ => 2) pathRank

def cycleExact : ParsimoniousReduction cycleProblem threeSatProblem :=
  RankedFifteenCNF.exact (fun _ => 2) cycleRank

def pathStrict : UniformReduction pathProblem threeSatProblem :=
  RankedFifteenCNF.strict (fun _ => 2) pathRank

def cycleStrict : UniformReduction cycleProblem threeSatProblem :=
  RankedFifteenCNF.strict (fun _ => 2) cycleRank

def pathDecision : DecisionReduction pathProblem threeSatProblem :=
  RankedFifteenCNF.decision (fun _ => 2) pathRank

def cycleDecision : DecisionReduction cycleProblem threeSatProblem :=
  RankedFifteenCNF.decision (fun _ => 2) cycleRank

def pathRaw : ParsimoniousReduction pathProblem satProblem :=
  CompleteWalkSAT.exact (fun _ => amount 2) pathRank

def cycleRaw : ParsimoniousReduction cycleProblem satProblem :=
  CompleteWalkSAT.exact (fun _ => amount 2) cycleRank

def pathStrictRaw : UniformReduction pathProblem satProblem :=
  CompleteWalkSAT.strict (fun _ => amount 2) pathRank

def cycleStrictRaw : UniformReduction cycleProblem satProblem :=
  CompleteWalkSAT.strict (fun _ => amount 2) cycleRank

end NPFormal.CompleteWalkFifteen
