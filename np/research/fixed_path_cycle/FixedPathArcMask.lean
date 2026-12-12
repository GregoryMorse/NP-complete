import FixedCyclePaths

set_option autoImplicit false

namespace NPFormal.FixedPathArcMask

open PermutationMatrix

theorem positive (g : FixedCyclePaths.Instance) : 0 < g.graph.n :=
  Nat.zero_lt_of_lt g.start.isLt

/-- Optionally drop the direct start-to-finish arc when another vertex
must occur between the specified endpoints. -/
abbrev Kept (dropDirect : Bool) (g : FixedCyclePaths.Instance)
    (u v : Fin g.graph.n) : Prop :=
  u ≠ g.finish ∧ v ≠ g.start ∧
    ¬(dropDirect = true ∧ 2 < g.graph.n ∧ u = g.start ∧ v = g.finish)

def trim (dropDirect : Bool) (g : FixedCyclePaths.Instance)
    (u v : Fin g.graph.n) : Bool :=
  if Kept dropDirect g u v then g.graph.adjacent u v else false

theorem consecutive_kept (dropDirect : Bool) (g : FixedCyclePaths.Instance)
    (p : Permutation g.graph.n) (ends : FixedCyclePaths.endpoints g p)
    (i j : Fin g.graph.n) (step : j.val = i.val+1) :
    Kept dropDirect g (p.val i) (p.val j) := by
  have differentFinish : p.val i ≠ g.finish := by
    intro finish
    have same := congrArg Fin.val (p.property.1 _ _ (finish.trans ends.2.symm))
    change i.val=g.graph.n-1 at same
    have bound := j.isLt
    omega
  have differentStart : p.val j ≠ g.start := by
    intro start
    have same := congrArg Fin.val (p.property.1 _ _ (start.trans ends.1.symm))
    change j.val=0 at same
    omega
  refine ⟨differentFinish,differentStart,?_⟩
  rintro ⟨_,large,atStart,atFinish⟩
  have first := congrArg Fin.val (p.property.1 _ _ (atStart.trans ends.1.symm))
  have final := congrArg Fin.val (p.property.1 _ _ (atFinish.trans ends.2.symm))
  change i.val=0 at first
  change j.val=g.graph.n-1 at final
  omega

theorem steps_iff (dropDirect : Bool) (g : FixedCyclePaths.Instance)
    (p : Permutation g.graph.n) (ends : FixedCyclePaths.endpoints g p) :
    PathCycleSemantics.steps (trim dropDirect g) p ↔ PathCycleSemantics.steps g.graph.adjacent p := by
  constructor <;> intro walk i j step
  · have edge := walk i j step
    rwa [trim,ite_eq_left (consecutive_kept dropDirect g p ends i j step)] at edge
  · rw [trim,ite_eq_left (consecutive_kept dropDirect g p ends i j step)]
    exact walk i j step

theorem same_end_empty (g : FixedCyclePaths.Instance) (large : 1 < g.graph.n)
    (same : g.start = g.finish) (w : Solutions FixedCyclePaths.problem g) : False := by
  have positions := congrArg Fin.val
    (w.val.property.1 _ _ (w.property.2.1.trans (same.trans w.property.2.2.symm)))
  change 0=g.graph.n-1 at positions
  omega

end NPFormal.FixedPathArcMask
