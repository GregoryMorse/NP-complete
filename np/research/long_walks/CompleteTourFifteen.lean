import CompleteWalkFifteen
import NPFormal.WeightedTours
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CompleteTourFifteen
open CompleteWalkRank (Complete graph)
open RankedFifteenBounds (amount)
open PermutationMatrix (Permutation)

def pathProblem : Problem where
  Instance := Complete 5
  Witness g := PathCycleSemantics.problem.Witness (graph g)
  valid g w := PathCycleSemantics.problem.valid (graph g) w

def cycleProblem : Problem where
  Instance := Complete 6
  Witness g := HamiltonianEncoding.problem.Witness (graph g)
  valid g w := HamiltonianEncoding.problem.valid (graph g) w

def pathRank (g : pathProblem.Instance) : WitnessEquiv (Solutions pathProblem g) (Fin (amount 2)) :=
  ((CompleteWalkRank.pathEnds (n:=3) g).trans (OrientedPermutationRank.ends 3)).trans
    (WitnessEquiv.finCast (by decide +kernel))

def cycleRank (g : cycleProblem.Instance) : WitnessEquiv (Solutions cycleProblem g) (Fin (amount 2)) :=
  (SpanningLongestCycle.witnesses (graph g) rfl).trans (CompleteWalkFifteen.cycleRank g)

def allEdges (n : Nat) : Complete n :=
  ⟨fun i j => decide (i≠j),fun _ _ h => decide_eq_true h⟩

theorem cost_bound (g : WeightedTours.Instance) (limit : Nat)
    (upper : ∀ i j,g.weight i j≤limit) (p : Permutation g.n) :
    WeightedTours.cost g p≤g.n*limit := by
  simpa only [WeightedTours.cost,List.length_finRange,Nat.mul_comm limit g.n] using
    FiniteRegions.mass_le_const (List.finRange g.n)
      (fun i => g.weight (p.val i) (p.val (HamiltonianMatrix.next i))) limit (fun _ _ => upper _ _)

/-- A budget that covers every tour leaves exactly the complete-graph cycle relation. -/
theorem loose_tours (g : WeightedTours.Instance) (limit : Nat)
    (upper : ∀ i j,g.weight i j≤limit) (affordable : g.n*limit≤g.budget) (p : Permutation g.n) :
    WeightedTours.accepts g p ↔ HamiltonianEncoding.accepts (graph (allEdges g.n)) p := by
  by_cases large : 3≤g.n
  · have fromTour : WeightedTours.accepts g p ↔ WeightedTours.Valid g large p := by
      simp [WeightedTours.accepts,large]
    have fromCycle : HamiltonianEncoding.accepts (graph (allEdges g.n)) p ↔
        HamiltonianMatrix.Valid (allEdges g.n).adjacent false large p := by
      simp [HamiltonianEncoding.accepts,graph,large]
    rw [fromTour,fromCycle]
    constructor
    · intro w
      exact ⟨w.1,CompleteWalkRank.around (allEdges g.n) (by omega) p,fun _ => w.2.2⟩
    · intro w
      exact ⟨w.1,Nat.le_trans (cost_bound g limit upper p) affordable,w.2.2 rfl⟩
  · simp [WeightedTours.accepts,HamiltonianEncoding.accepts,graph,large]

structure LooseSix where
  data : WeightedTours.Instance
  order : data.n=6
  limit : Nat
  upper : ∀ i j,data.weight i j≤limit
  affordable : data.n*limit≤data.budget

def tourProblem : Problem where
  Instance := LooseSix
  Witness g := WeightedTours.problem.Witness g.data
  valid g w := WeightedTours.problem.valid g.data w

private def sizedCycle {n : Nat} (order : n=6) (g : Complete n) :
    WitnessEquiv (Solutions HamiltonianEncoding.problem (graph g)) (Fin (amount 2)) := by
  subst n
  exact cycleRank g

def tourRank (g : tourProblem.Instance) : WitnessEquiv (Solutions tourProblem g) (Fin (amount 2)) :=
  ((WitnessEquiv.refl (Permutation g.data.n)).restrict _ _
    (loose_tours g.data g.limit g.upper g.affordable)).trans (sizedCycle g.order (allEdges _))

end NPFormal.CompleteTourFifteen
