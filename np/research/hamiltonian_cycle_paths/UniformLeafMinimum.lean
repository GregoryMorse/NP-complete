import DirectedUndirectedPaths
import SelectorWalk
import SplitArcTape

namespace NPFormal.UniformLeafMinimum

open HamiltonianMatrix TraversalNeighbors

def counterexample : DirectedSplit.Instance :=
  ⟨3,SplitArcTape.edgeAdj [(0,1),(1,0),(2,0)]⟩

theorem no_cycle : ¬Nonempty (Solutions DirectedSplit.problem counterexample) := by
  rintro ⟨w⟩
  let tour := (DirectedSplit.sourceWitnesses counterexample (by decide)).encode w
  have emptyColumn : ∀ u : Fin 3, counterexample.adjacent u (2 : Fin 3) = false := by decide
  obtain ⟨pos, hit⟩ := tour.val.property.2 (2 : Fin 3)
  have incoming := tour.property.2 (previous pos)
  have rewind : next (previous pos) = pos :=
    TraversalNeighbors.next_previous (by decide : 2 ≤ 3) pos
  have wrong := (congrArg (counterexample.adjacent (tour.val.val (previous pos)))
    ((congrArg tour.val.val rewind).trans hit)).symm.trans incoming
  exact Bool.false_ne_true ((emptyColumn _).symm.trans wrong)

def withoutLeaves (g : DirectedSplit.Instance) : HamiltonianEncoding.Instance :=
  if live : 2 ≤ g.n then
    ⟨g.n*3,false,OneLeafCyclePath.cut (by omega) (SplitPathGraph.adjacent g.adjacent)⟩
  else DirectedUndirectedPaths.target g

def withLeaves (present : Bool) (g : DirectedSplit.Instance) : HamiltonianEncoding.Instance :=
  if present then DirectedUndirectedPaths.target g else withoutLeaves g

def falsePath : Solutions PathCycleSemantics.problem (withoutLeaves counterexample) := by
  let word : List (Fin 9) := [1,2,3,4,5,0,8,7,6]
  let perm := SelectorWalk.permutationOfWord word (by decide : word.length = 9)
    (by decide) (by decide)
  refine ⟨perm, ?_⟩
  constructor
  · change ∀ i j : Fin 9, j.val=i.val+1 →
      (withoutLeaves counterexample).adjacent (perm.val i) (perm.val j)=true
    decide
  · intro _
    change ∀ i j : Fin 9, i.val=0 → j.val+1=9 → 2≤9 → (perm.val i).val<(perm.val j).val
    decide

/-- In the uniform class that keeps the split graph after cutting its root seam
and optionally adds the designated in-port leaf on every live input, feasibility alone forces the leaf. -/
theorem leaf_required (present : Bool)
    (sound : ∀ g, Nonempty (Solutions PathCycleSemantics.problem (withLeaves present g)) →
      Nonempty (Solutions DirectedSplit.problem g)) :
    present = true := by
  cases present
  · exact (no_cycle (sound counterexample ⟨falsePath⟩)).elim
  · rfl

/-- Every fixed pendant-vertex budget for the same seam-cut layout must be positive.
Only the zero-budget branch is needed for this lower bound. -/
theorem positive_budget (leaves : Nat) (construct : DirectedSplit.Instance → HamiltonianEncoding.Instance)
    (zeroBudget : leaves = 0 → construct counterexample = withoutLeaves counterexample)
    (sound : ∀ g, Nonempty (Solutions PathCycleSemantics.problem (construct g)) →
      Nonempty (Solutions DirectedSplit.problem g)) :
    1 ≤ leaves := by
  by_cases none : leaves = 0
  · have path : Nonempty (Solutions PathCycleSemantics.problem (construct counterexample)) := by
      rw [zeroBudget none]
      exact ⟨falsePath⟩
    exact (no_cycle (sound counterexample path)).elim
  · omega

end NPFormal.UniformLeafMinimum
