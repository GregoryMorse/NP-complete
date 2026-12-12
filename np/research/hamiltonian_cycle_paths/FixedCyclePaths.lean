import DirectedCyclePaths

namespace NPFormal.FixedCyclePaths

open PermutationMatrix

structure Instance where
  graph : HamiltonianEncoding.Instance
  start : Fin graph.n
  finish : Fin graph.n

def endpoints (g : Instance) (p : Permutation g.graph.n) : Prop :=
  let positive := Nat.zero_lt_of_lt g.start.isLt
  p.val (PathCycleSemantics.head g.graph.n positive) = g.start ∧
    p.val (PathCycleSemantics.tail g.graph.n positive) = g.finish

def problem : Problem where
  Instance := Instance
  Witness g := Permutation g.graph.n
  valid g p := PathCycleSemantics.problem.valid g.graph p ∧ endpoints g p

theorem positive_order (s : DirectedSplit.Instance) : 0 < (DirectedCyclePaths.graph s).n := by
  rw [DirectedCyclePaths.graph_order]
  unfold DirectedCyclePaths.outputOrder
  split <;> omega

private def withEndpoints (g : HamiltonianEncoding.Instance) (positive : 0 < g.n) : Instance :=
  ⟨g, PathCycleSemantics.head g.n positive, PathCycleSemantics.tail g.n positive⟩

def target (s : DirectedSplit.Instance) : Instance :=
  withEndpoints (DirectedCyclePaths.graph s) (positive_order s)

private theorem endpointsAt (s : DirectedSplit.Instance) :
    ∀ (positive : 0 < (DirectedCyclePaths.graph s).n)
      (p : Solutions PathCycleSemantics.problem (DirectedCyclePaths.graph s)),
      endpoints (withEndpoints (DirectedCyclePaths.graph s) positive) p.val := by
  by_cases live : 2 ≤ s.n
  · have shape : DirectedCyclePaths.graph s =
        (⟨s.n+1,true,DirectedCyclePaths.adjacent live s.adjacent⟩ : HamiltonianEncoding.Instance) := by
      simp only [DirectedCyclePaths.graph, dite_eq_left live]
    rw [shape]
    intro _ p
    exact DirectedCyclePaths.forced_endpoints live s.adjacent p.val p.property.1
  · have shape : DirectedCyclePaths.graph s = DirectedCyclePaths.emptyGraph := by
      simp only [DirectedCyclePaths.graph, dite_eq_right live]
    rw [shape]
    intro _ p
    exact (DirectedCyclePaths.empty_path p).elim

theorem endpoints_forced (s : DirectedSplit.Instance)
    (p : Solutions PathCycleSemantics.problem (DirectedCyclePaths.graph s)) :
    endpoints (target s) p.val :=
  endpointsAt s (positive_order s) p

def pathWitnesses (s : DirectedSplit.Instance) :
    WitnessEquiv (Solutions PathCycleSemantics.problem (DirectedCyclePaths.graph s))
      (Solutions problem (target s)) where
  encode p := ⟨p.val,p.property,endpoints_forced s p⟩
  decode p := ⟨p.val,p.property.1⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def witnesses (s : DirectedSplit.Instance) :
    WitnessEquiv (Solutions DirectedSplit.problem s) (Solutions problem (target s)) :=
  (DirectedCyclePaths.pathWitnesses s).trans (pathWitnesses s)

def reduction : ParsimoniousReduction DirectedSplit.problem problem where
  map := target
  witnesses := witnesses

end NPFormal.FixedCyclePaths
