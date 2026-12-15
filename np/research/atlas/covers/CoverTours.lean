import CoverLayout
import FixedCyclePaths
import NPFormal.TraversalNeighbors
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverTours
open PermutationMatrix CoverLayout CoverSearch HamiltonianMatrix
variable {n : Nat}

/-- A tour induces a bijection from each visited label to its successor.
    The finite inverse is used only in this proof, never by the optimizer. -/
theorem successor (large : 2 ≤ n) (p : Permutation n) :
    ∃ m : Permutation n, ∀ i, m.val (p.val i) = p.val (next i) := by
  let inv := fun x => Classical.choose (p.property.2 x)
  have right (x) : p.val (inv x) = x := Classical.choose_spec (p.property.2 x)
  have left (i) : inv (p.val i) = i := p.property.1 _ _ (right _)
  let f := fun x => p.val (next (inv x))
  have link (i) : f (p.val i) = p.val (next i) := by simp [f,left]
  refine ⟨⟨f,?_,?_⟩,link⟩
  · intro i j e
    have same := congrArg TraversalNeighbors.previous (p.property.1 _ _ e)
    simp only [TraversalNeighbors.previous_next large] at same
    exact (right i).symm.trans ((congrArg p.val same).trans (right j))
  · intro x
    obtain ⟨i,rfl⟩ := p.property.2 x
    exact ⟨p.val (TraversalNeighbors.previous i),(link _).trans
      (congrArg p.val (TraversalNeighbors.next_previous large i))⟩

theorem tour {k : Nat} (l : Layout n k) (large : 2 ≤ k) (d : Bool)
    (g : Adj n) (p : Permutation k) :
    Traversal (l.lift (trim l d g)) p.val ↔ Traversal (l.lift g) p.val := by
  obtain ⟨m,link⟩ := successor large p
  have asCover (r : Adj k) : Traversal r p.val ↔ Fits r m := by
    constructor
    · intro h x
      obtain ⟨i,rfl⟩ := p.property.2 x
      rw [link]
      exact h i
    · intro h i
      rw [← link]
      exact h _
  exact (asCover _).trans ((covers l d g m).trans (asCover _).symm)

theorem circular (large : 2 ≤ n) (d : Bool) (g : Adj n) (p : Permutation n) :
    Traversal (trim (cycle n) d g) p.val ↔ Traversal g p.val :=
  tour (cycle n) large d g p

theorem masked (pos : 0 < n) (d : Bool) (g : Adj n) (outgoing incoming : Fin n → Bool)
    (p : Permutation n) :
    (PathCycleSemantics.steps (trim (path outgoing incoming) d g) p ∧
        PathCycleSemantics.rootOK pos outgoing incoming p) ↔
      (PathCycleSemantics.steps g p ∧ PathCycleSemantics.rootOK pos outgoing incoming p) := by
  rw [← PathCycleSemantics.traversal,← PathCycleSemantics.traversal]
  exact tour (path outgoing incoming) (by omega) d g (RootedPermutation.add p).val

theorem steps (d : Bool) (g : Adj n) (p : Permutation n) :
    PathCycleSemantics.steps (trim (free n) d g) p ↔ PathCycleSemantics.steps g p := by
  by_cases pos : 0 < n
  · simpa [PathCycleSemantics.rootOK,free] using
      masked pos d g (fun _ => true) (fun _ => true) p
  constructor <;> intro _ i <;> have := i.isLt <;> omega

def graph (g : HamiltonianEncoding.Instance) {k : Nat} (l : Layout g.n k) :
    HamiltonianEncoding.Instance := ⟨g.n,g.directed,trim l g.directed g.adjacent⟩

def cycles : ParsimoniousReduction HamiltonianEncoding.problem HamiltonianEncoding.problem where
  map g := graph g (cycle g.n)
  witnesses g := (WitnessEquiv.refl (Permutation g.n)).restrict _ _ (by
    intro w
    change HamiltonianEncoding.accepts g w ↔ HamiltonianEncoding.accepts (graph g (cycle g.n)) w
    unfold HamiltonianEncoding.accepts
    simp only [graph]
    by_cases large : (if g.directed then 2 else 3) ≤ g.n
    · have bound : 2 ≤ g.n := by split at large <;> omega
      erw [dite_eq_left large,dite_eq_left large]
      simp only [Valid,circular bound]
    erw [dite_eq_right large,dite_eq_right large])

def paths : ParsimoniousReduction PathCycleSemantics.problem PathCycleSemantics.problem where
  map g := graph g (free g.n)
  witnesses g := (WitnessEquiv.refl (Permutation g.n)).restrict _ _ (by
    intro w
    exact and_congr (steps g.directed g.adjacent w).symm Iff.rfl)

def endpoints (g : FixedCyclePaths.Instance) : FixedCyclePaths.Instance :=
  ⟨graph g.graph (fixed g.start g.finish),g.start,g.finish⟩

theorem pinned (g : FixedCyclePaths.Instance) (p : Permutation g.graph.n) :
    FixedCyclePaths.problem.valid (endpoints g) p ↔ FixedCyclePaths.problem.valid g p := by
  have h := masked (Nat.zero_lt_of_lt g.start.isLt) g.graph.directed g.graph.adjacent
    (fun i => i == g.start) (fun j => j == g.finish) p
  simp only [PathCycleSemantics.rootOK,beq_iff_eq] at h
  change (PathCycleSemantics.steps (trim (fixed g.start g.finish) g.graph.directed g.graph.adjacent) p ∧
    PathCycleSemantics.direction g.graph.directed p) ∧ FixedCyclePaths.endpoints g p ↔
    (PathCycleSemantics.steps g.graph.adjacent p ∧ PathCycleSemantics.direction g.graph.directed p) ∧
      FixedCyclePaths.endpoints g p
  exact ⟨fun ⟨⟨s,o⟩,e⟩ => ⟨⟨(h.mp ⟨s,e⟩).1,o⟩,e⟩,
         fun ⟨⟨s,o⟩,e⟩ => ⟨⟨(h.mpr ⟨s,e⟩).1,o⟩,e⟩⟩

def specified : ParsimoniousReduction FixedCyclePaths.problem FixedCyclePaths.problem where
  map := endpoints
  witnesses g := (WitnessEquiv.refl (Permutation g.graph.n)).restrict _ _ (fun p => (pinned g p).symm)

end NPFormal.CoverTours
