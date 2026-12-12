import AnchorArcMask

namespace NPFormal.DegreeTwoHamiltonian

open SupportedArcs PairLocalDecision PermutationMatrix HamiltonianMatrix
open TraversalSymmetry TraversalNeighbors

def permission {n : Nat} (anchor left right : Fin n) : Adj n :=
  AnchorArcMask.permission anchor (· = left) (· = right)

structure Neighbors {n : Nat} (a : Adj n) (anchor left right : Fin n) : Prop where
  lower : left.val < right.val
  left_edge : a anchor left = true
  right_edge : a anchor right = true
  only : ∀ v, a anchor v = true → v = left ∨ v = right

theorem restriction {n : Nat} (short : 2 ≤ n) (anchor left right : Fin n)
    (p : Permutation n) (i : Fin n) (atAnchor : p.val i = anchor) :
    Traversal (permission anchor left right) p.val ↔
      p.val (next i) = left ∧ p.val (previous i) = right :=
  AnchorArcMask.restriction short anchor _ _ p i atAnchor

theorem reverse_endpoints {n : Nat} (short : 2 ≤ n) (anchor left right : Fin n)
    (p : Permutation n) (i : Fin n) (atAnchor : p.val i = anchor) :
    Traversal (permission anchor left right) (reverse p).val ↔
      p.val (previous i) = left ∧ p.val (next i) = right :=
  AnchorArcMask.reverse_restriction short anchor _ _ p i atAnchor

theorem one_orientation {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (sym : ∀ u v, a u v = a v u) (anchor left right : Fin n)
    (neighbors : Neighbors a anchor left right) (p : Permutation n)
    (valid : Traversal a p.val) :
    Traversal (permission anchor left right) (reverse p).val ↔
      ¬ Traversal (permission anchor left right) p.val := by
  have short : 2 ≤ n := by omega
  obtain ⟨i,atAnchor⟩ := p.property.2 anchor
  rw [restriction short anchor left right p i atAnchor,
    reverse_endpoints short anchor left right p i atAnchor]
  have only : ∀ v, a (p.val i) v = true → v = left ∨ v = right := by
    simpa only [atAnchor] using neighbors.only
  have diff : left ≠ right := fun same => by
    have order := neighbors.lower
    rw [same] at order
    omega
  rcases degree_two large a sym p valid i left right only with front | back
  · simp [front.1, front.2, diff, Ne.symm diff]
  · simp [back.1, back.2, diff, Ne.symm diff]

def witnesses {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (sym : ∀ u v, a u v = a v u) (anchor left right : Fin n)
    (neighbors : Neighbors a anchor left right) :
    WitnessEquiv (CanonicalCycles large a)
      (RootedCycles (show 2 ≤ n by omega) (masked (permission anchor left right) a)) :=
  PairLocalExact.exactOnSource large _ a sym (one_orientation large a sym anchor left right neighbors)

theorem dropped_pair {n : Nat} (a : Adj n) (sym : ∀ u v, a u v = a v u)
    (simple : ∀ u, a u u = false) (anchor left right : Fin n)
    (neighbors : Neighbors a anchor left right) (u v : Fin n) (edge : a u v = true) :
    (!permission anchor left right u v) = true ↔ (u, v) = (left, anchor) ∨ (u, v) = (anchor, right) := by
  have leftNe : left ≠ anchor := fun eq => by
    have hit := neighbors.left_edge
    simp [eq, simple] at hit
  have rightNe : right ≠ anchor := fun eq => by
    have hit := neighbors.right_edge
    simp [eq, simple] at hit
  have diff : left ≠ right := fun equal => by
    have order := neighbors.lower
    rw [equal] at order
    omega
  by_cases tail : u = anchor
  · subst u
    rcases neighbors.only v edge with rfl | rfl
    · simp [permission, AnchorArcMask.permission, leftNe, diff]
    · simp [permission, AnchorArcMask.permission, rightNe, Ne.symm diff]
  · by_cases head : v = anchor
    · subst v
      have reverseEdge : a anchor u = true := by rwa [sym]
      rcases neighbors.only u reverseEdge with rfl | rfl
      · simp [permission, AnchorArcMask.permission, leftNe, diff]
      · simp [permission, AnchorArcMask.permission, rightNe, Ne.symm diff]
    · simp [permission, AnchorArcMask.permission, tail, head]

theorem parameters {n : Nat} (a : Adj n) (sym : ∀ u v, a u v = a v u)
    (simple : ∀ u, a u u = false) (anchor left right : Fin n)
    (neighbors : Neighbors a anchor left right) :
    (HamiltonianBounds.arcs (masked (permission anchor left right) a)).length =
      2 * (FiniteGraphCounts.edges a).length - 2 := by
  let keep := fun e : Fin n × Fin n => permission anchor left right e.1 e.2
  let all := HamiltonianBounds.arcs a
  let dropped := all.filter (fun e => !keep e)
  let expected := [(left, anchor), (anchor, right)]
  have leftNe : left ≠ anchor := fun eq => by
    have hit := neighbors.left_edge
    simp [eq, simple] at hit
  have rightNe : right ≠ anchor := fun eq => by
    have hit := neighbors.right_edge
    simp [eq, simple] at hit
  have classified (e : Fin n × Fin n) : e ∈ dropped ↔ e ∈ expected := by
    obtain ⟨u,v⟩ := e
    change (u,v) ∈ all.filter (fun e => !keep e) ↔ _
    rw [List.mem_filter]
    constructor
    · rintro ⟨inside, flag⟩
      have edge := ((PairLocalSizes.arc_mem a u v).mp inside).2
      simpa [expected] using (dropped_pair a sym simple anchor left right neighbors u v edge).mp flag
    · intro inside
      have shape : (u,v) = (left,anchor) ∨ (u,v) = (anchor,right) := by
        simpa [expected] using inside
      have inArcs : (u,v) ∈ all := by
        apply (PairLocalSizes.arc_mem a u v).mpr
        rcases shape with h | h <;> cases h
        · exact ⟨leftNe, by rw [sym]; exact neighbors.left_edge⟩
        · exact ⟨rightNe.symm, neighbors.right_edge⟩
      exact ⟨inArcs, (dropped_pair a sym simple anchor left right neighbors u v
        ((PairLocalSizes.arc_mem a u v).mp inArcs).2).mpr shape⟩
  have expectedUnique : expected.Nodup := by simp [expected, leftNe]
  have size := AnchorArcMask.masked_size (permission anchor left right) a expected
    expectedUnique classified
  rw [FiniteGraphCounts.doubled a sym, Nat.mul_comm] at size
  exact size

end NPFormal.DegreeTwoHamiltonian
