import GuardedRowIncidence

namespace NPFormal.RowOrientation

open PermutationMatrix HamiltonianMatrix TraversalNeighbors GuardedRowIncidence

def BoundaryArcs {n : Nat} (p : Permutation n)
    (leftGuard rightGuard leftPort rightPort : Fin n) (forward : Bool) : Prop :=
  if forward then
    p.val (next leftGuard) = p.val leftPort ∧ p.val (previous rightGuard) = p.val rightPort
  else
    p.val (previous leftGuard) = p.val leftPort ∧ p.val (next rightGuard) = p.val rightPort

theorem occurrence_boundary {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (p : Permutation n) (walk : Traversal a p.val) (input output leftGuard rightGuard clause : Fin n)
    (shape : OccurrenceShape a (p.val input) (p.val output) (p.val leftGuard) (p.val rightGuard) clause)
    (forceInput : p.val (previous input) = p.val leftGuard ∨ p.val (next input) = p.val leftGuard)
    (forceOutput : p.val (previous output) = p.val rightGuard ∨ p.val (next output) = p.val rightGuard) :
    ∃ forward, BoundaryArcs p leftGuard rightGuard input output forward := by
  have short : 2 ≤ n := by omega
  rcases occurrence_traverses large a p walk input output _ _ clause shape forceInput forceOutput
      with before | after
  · exact ⟨true, previous_incidence short p input leftGuard before.1,
      next_incidence short p output rightGuard before.2.1⟩
  · exact ⟨false, next_incidence short p input leftGuard after.1,
      previous_incidence short p output rightGuard after.2.1⟩

theorem reverse_roles {n : Nat} (p : Permutation n)
    (leftGuard rightGuard leftPort rightPort : Fin n) (forward : Bool) :
    BoundaryArcs p rightGuard leftGuard rightPort leftPort forward ↔
      BoundaryArcs p leftGuard rightGuard leftPort rightPort (!forward) := by
  cases forward <;> simp [BoundaryArcs, and_comm]

theorem shared_guard_agrees {n : Nat} (p : Permutation n)
    (leftGuard centerGuard rightGuard firstLeft firstRight secondLeft secondRight : Fin n)
    (first second : Bool) (different : p.val firstRight ≠ p.val secondLeft)
    (one : BoundaryArcs p leftGuard centerGuard firstLeft firstRight first)
    (two : BoundaryArcs p centerGuard rightGuard secondLeft secondRight second) :
    first = second := by
  cases first <;> cases second
  · rfl
  · have same := one.2.symm.trans two.1
    exact (different same).elim
  · have same := one.2.symm.trans two.1
    exact (different same).elim
  · rfl

private theorem adjacent_equal {k : Nat} (direction : Fin k → Bool)
    (adjacent : ∀ i j : Fin k, j.val = i.val + 1 → direction i = direction j) (i j : Fin k) :
    direction i = direction j := by
  let first : Fin k := ⟨0, by have := i.isLt; omega⟩
  have agrees (u : Nat) (inside : u < k) : direction ⟨u,inside⟩ = direction first := by
    induction u with
    | zero => rfl
    | succ u ih =>
      have bound : u < k := by omega
      exact (adjacent ⟨u,bound⟩ ⟨u+1,inside⟩ rfl).symm.trans (ih bound)
  exact (agrees i.val i.isLt).trans (agrees j.val j.isLt).symm

theorem row_has_one_orientation {n k : Nat} (p : Permutation n)
    (guard : Fin (k+1) → Fin n) (leftPort rightPort : Fin k → Fin n) (direction : Fin k → Bool)
    (profile : ∀ i, BoundaryArcs p (guard i.castSucc) (guard i.succ) (leftPort i) (rightPort i) (direction i))
    (different : ∀ i j : Fin k, j.val = i.val + 1 → p.val (rightPort i) ≠ p.val (leftPort j)) :
    ∀ i j, direction i = direction j := by
  apply adjacent_equal direction
  intro i j nextIndex
  have share : j.castSucc = i.succ := Fin.ext nextIndex
  exact shared_guard_agrees p _ _ _ _ _ _ _ _ _
    (different i j nextIndex) (profile i) (by simpa only [share] using profile j)

end NPFormal.RowOrientation
