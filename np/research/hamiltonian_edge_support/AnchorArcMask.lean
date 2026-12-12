import PairLocalSizes
import NPFormal.TraversalNeighbors

namespace NPFormal.AnchorArcMask

open SupportedArcs PairLocalDecision PermutationMatrix HamiltonianMatrix
open TraversalSymmetry TraversalNeighbors

def permission {n : Nat} (anchor : Fin n) (leaves enters : Fin n → Prop)
    [DecidablePred leaves] [DecidablePred enters] : Adj n :=
  fun u v => decide ((u = anchor → leaves v) ∧ (v = anchor → enters u))

theorem restriction {n : Nat} (short : 2 ≤ n) (anchor : Fin n)
    (leaves enters : Fin n → Prop) [DecidablePred leaves] [DecidablePred enters]
    (p : Permutation n) (i : Fin n) (atAnchor : p.val i = anchor) :
    Traversal (permission anchor leaves enters) p.val ↔
      leaves (p.val (next i)) ∧ enters (p.val (previous i)) := by
  constructor
  · intro valid
    have out := (of_decide_eq_true (valid i)).1 atAnchor
    have back := (of_decide_eq_true (valid (previous i))).2
    rw [next_previous short] at back
    exact ⟨out, back atAnchor⟩
  · intro endpoints j
    apply decide_eq_true
    refine ⟨fun start => ?_, fun finish => ?_⟩
    · have eq := p.property.1 _ _ (start.trans atAnchor.symm)
      simpa only [eq] using endpoints.1
    · have eq := p.property.1 _ _ (finish.trans atAnchor.symm)
      have prev := congrArg previous eq
      rw [previous_next short] at prev
      simpa only [prev] using endpoints.2

theorem reverse_at {n : Nat} (p : Permutation n) (i : Fin n) :
    (reverse p).val (-i) = p.val i :=
  congrArg p.val (CyclicPositions.neg_neg i)

theorem reverse_next {n : Nat} (p : Permutation n) (i : Fin n) :
    (reverse p).val (next (-i)) = p.val (previous i) := rfl

theorem reverse_previous {n : Nat} (p : Permutation n) (i : Fin n) :
    (reverse p).val (previous (-i)) = p.val (next i) := by
  change p.val (-(previous (-i))) = _
  simp only [previous, CyclicPositions.neg_neg]

theorem reverse_restriction {n : Nat} (short : 2 ≤ n) (anchor : Fin n)
    (leaves enters : Fin n → Prop) [DecidablePred leaves] [DecidablePred enters]
    (p : Permutation n) (i : Fin n) (atAnchor : p.val i = anchor) :
    Traversal (permission anchor leaves enters) (reverse p).val ↔
      leaves (p.val (previous i)) ∧ enters (p.val (next i)) := by
  rw [restriction short anchor leaves enters (reverse p) (-i) ((reverse_at p i).trans atAnchor),
    reverse_next, reverse_previous]

theorem filtered_size {A : Type} (items gone : List A) (keep : A → Bool)
    (uniqueItems : items.Nodup) (uniqueGone : gone.Nodup)
    (missing : ∀ x, x ∈ items.filter (fun y => !keep y) ↔ x ∈ gone) :
    (items.filter keep).length = items.length - gone.length := by
  have uniqueDrop : (items.filter (fun y => !keep y)).Nodup := uniqueItems.filter _
  have size := Nat.le_antisymm (uniqueDrop.length_le_of_subset (fun x h => (missing x).mp h))
    (uniqueGone.length_le_of_subset (fun x h => (missing x).mpr h))
  have split := List.length_eq_countP_add_countP keep (l := items)
  simp only [List.countP_eq_length_filter] at split
  have invert : (fun x => decide (¬keep x = true)) = (fun x => !keep x) := by
    funext x
    cases keep x <;> rfl
  rw [invert, size] at split
  exact Nat.eq_sub_of_add_eq split.symm

theorem masked_size {n : Nat} (mask a : Adj n) (gone : List (Fin n × Fin n))
    (unique : gone.Nodup)
    (missing : ∀ x, x ∈ (HamiltonianBounds.arcs a).filter (fun e => !mask e.1 e.2) ↔ x ∈ gone) :
    (HamiltonianBounds.arcs (masked mask a)).length = (HamiltonianBounds.arcs a).length - gone.length := by
  rw [PairLocalSizes.masked_arc_list]
  apply filtered_size _ gone _ _ unique missing
  rw [PairLocalSizes.arcs_as_pairs]
  exact (FiniteGraphCounts.allPairs n).nodup.filter _

end NPFormal.AnchorArcMask
