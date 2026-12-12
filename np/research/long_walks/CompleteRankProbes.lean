import RankKnapsack
import WalkCNFProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.CompleteRankProbes
open Lean
open NumericRouteProbes (View sat three knapsack)

def graph (n : Nat) : CompleteWalkRank.Complete n :=
  ⟨fun a b => decide (a≠b),fun _ _ h => decide_eq_true h⟩

def exactRows {P Q : Problem} (p : P.Instance) (r : ParsimoniousReduction P Q)
    (view : View Q) (words : List (Solutions P p)) (render : Solutions P p → Json) : Json :=
  let q := r.map p
  let pairs := if words.isEmpty then [] else
    let e := r.witnesses p
    words.map (fun w =>
      let out := e.encode w
      Json.arr #[render w,toJson (List.ofFn ((view.models q).encode out).val),render (e.decode out)])
  Json.mkObj [("target",view.data q),("pairs",toJson pairs)]

def taggedRows {P Q : Problem} (p : P.Instance) (r : UniformReduction P Q)
    (view : View Q) (words : List (Solutions P p)) (render : Solutions P p → Json) : Json :=
  let q := r.map p
  let pairs := if words.isEmpty then [] else
    let e := r.witnesses p
    words.flatMap (fun w => (List.finRange (r.factor p)).map fun tag =>
      let out := e.decode (w,tag)
      let back := e.encode out
      Json.arr #[render w,toJson tag.val,toJson (List.ofFn ((view.models q).encode out).val),
        render back.1,toJson back.2.val])
  Json.mkObj [("target",view.data q),("factor",toJson (r.factor p)),("pairs",toJson pairs)]

def profile {P : Problem} (p : P.Instance) (q : Nat) (rank : WitnessEquiv (Solutions P p) (Fin q))
    (render : Solutions P p → Json) (limit : Nat)
    (f : ParsimoniousReduction P satProblem) (f2 : UniformReduction P satProblem)
    (d : DecisionReduction P satProblem) (s : ParsimoniousReduction P NumericILP.knapsackProblem)
    (sd : DecisionReduction P NumericILP.knapsackProblem) : IO Unit := do
  let words := (List.finRange (min q limit)).map fun i =>
    rank.decode ⟨i.val,Nat.lt_of_lt_of_le i.isLt (Nat.min_le_left _ _)⟩
  let f3 := f.trans TypedCNF.exactPrefix
  let s2 := RankKnapsack.strict s
  IO.println (Json.mkObj [
    ("count",toJson q),("ranks",toJson (words.map (fun w => Json.arr #[toJson (rank.encode w).val,render w]))),
    ("decision",sat.data (d.map p)),("numericDecision",knapsack.data (sd.map p)),
    ("sat",exactRows p f sat words render),("rawSat",taggedRows p f2 sat words render),
    ("three",exactRows p f3 three words render),
    ("rawThree",taggedRows p (CompleteWalkSAT.narrowStrict f2) three words render),
    ("knapsack",exactRows p s knapsack words render),("rawKnapsack",taggedRows p s2 knapsack words render),
    ("numericVector",toJson (RankKnapsack.vector (s.map p))),
    ("rawNumericVector",toJson (RankKnapsack.vector (s2.map p)))]).compress

def path (n limit : Nat) : IO Unit :=
  let p : CompleteWalkRank.pathProblem.Instance := ⟨n,graph (n+2)⟩
  profile p (OrientedPermutationRank.count n) (CompleteWalkRank.pathRank p.2)
    (WalkCNFProbes.code ∘ Subtype.val) limit CompleteWalkSAT.pathExact CompleteWalkSAT.pathStrict
    CompleteWalkSAT.pathDecision RankKnapsack.path
    (RankKnapsack.decision (fun p : CompleteWalkRank.pathProblem.Instance => OrientedPermutationRank.count p.1)
      (fun p => OrientedPermutationRank.positive p.1) (fun p => CompleteWalkRank.pathRank p.2))

def cycle (n limit : Nat) : IO Unit :=
  let p : CompleteWalkRank.cycleProblem.Instance := ⟨n,graph (n+3)⟩
  profile p (OrientedPermutationRank.count n) (CompleteWalkRank.cycleRank p.2)
    (WalkCNFProbes.code ∘ Subtype.val) limit CompleteWalkSAT.cycleExact CompleteWalkSAT.cycleStrict
    CompleteWalkSAT.cycleDecision RankKnapsack.cycle
    (RankKnapsack.decision (fun p : CompleteWalkRank.cycleProblem.Instance => OrientedPermutationRank.count p.1)
      (fun p => OrientedPermutationRank.positive p.1) (fun p => CompleteWalkRank.cycleRank p.2))

def threshold (n b : Nat) : IO Unit := do
  let p := RankThresholdWeights.compile n b
  IO.println (Json.mkObj [("bits",toJson n),("cutoff",toJson b),
    ("weights",toJson (List.ofFn p.weights)),("capacity",toJson p.capacity)]).compress

end NPFormal.CompleteRankProbes
