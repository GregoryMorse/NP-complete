import AnchorArcMask

namespace NPFormal.DegreeThreeHamiltonian

open SupportedArcs PairLocalDecision PermutationMatrix HamiltonianMatrix
open TraversalSymmetry TraversalNeighbors

structure Neighbors {n : Nat} (a : Adj n) (anchor left middle right : Fin n) : Prop where
  lower : left.val < middle.val
  upper : middle.val < right.val
  left_edge : a anchor left = true
  right_edge : a anchor right = true
  only : ∀ v, a anchor v = true → v = left ∨ v = middle ∨ v = right

def permission {n : Nat} (anchor left right : Fin n) : Adj n :=
  AnchorArcMask.permission anchor (· ≠ right) (· ≠ left)

theorem pair_order {n : Nat} (left middle right u v : Fin n)
    (lower : left.val < middle.val) (upper : middle.val < right.val)
    (uin : u = left ∨ u = middle ∨ u = right)
    (vin : v = left ∨ v = middle ∨ v = right) (distinct : u ≠ v) :
    (u ≠ right ∧ v ≠ left) ↔ u.val < v.val := by
  have lm : left ≠ middle := fun eq => by
    have same := congrArg Fin.val eq
    omega
  have mr : middle ≠ right := fun eq => by
    have same := congrArg Fin.val eq
    omega
  have lr : left ≠ right := fun eq => by
    have same := congrArg Fin.val eq
    omega
  rcases uin with rfl | rfl | rfl <;> rcases vin with rfl | rfl | rfl <;>
    first | contradiction | simp [mr, lr, lm.symm, lr.symm] <;> omega

theorem ordered_orientations {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (sym : ∀ u v, a u v = a v u) (anchor left middle right : Fin n)
    (neighbors : Neighbors a anchor left middle right)
    (p : Permutation n) (valid : Traversal a p.val) (i : Fin n) (atAnchor : p.val i = anchor) :
    (Traversal (permission anchor left right) p.val ↔
      (p.val (next i)).val < (p.val (previous i)).val) ∧
    (Traversal (permission anchor left right) (reverse p).val ↔
      (p.val (previous i)).val < (p.val (next i)).val) := by
  have short : 2 ≤ n := by omega
  have front := valid i
  have back := traversal_previous short a sym p valid i
  rw [atAnchor] at front back
  have distinct : p.val (next i) ≠ p.val (previous i) :=
    fun eq => next_ne_previous large i (p.property.1 _ _ eq)
  have f := neighbors.only _ front
  have b := neighbors.only _ back
  unfold permission
  rw [AnchorArcMask.restriction short anchor _ _ p i atAnchor,
    AnchorArcMask.reverse_restriction short anchor _ _ p i atAnchor]
  exact ⟨pair_order left middle right _ _ neighbors.lower neighbors.upper f b distinct,
    pair_order left middle right _ _ neighbors.lower neighbors.upper b f distinct.symm⟩

theorem one_orientation {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (sym : ∀ u v, a u v = a v u) (anchor left middle right : Fin n)
    (neighbors : Neighbors a anchor left middle right) (p : Permutation n)
    (valid : Traversal a p.val) :
    Traversal (permission anchor left right) (reverse p).val ↔
      ¬ Traversal (permission anchor left right) p.val := by
  obtain ⟨i,atAnchor⟩ := p.property.2 anchor
  have order := ordered_orientations large a sym anchor left middle right neighbors p valid i atAnchor
  rw [order.1, order.2]
  have distinct : (p.val (next i)).val ≠ (p.val (previous i)).val :=
    fun eq => next_ne_previous large i (p.property.1 _ _ (Fin.ext eq))
  omega

def witnesses {n : Nat} (large : 3 ≤ n) (a : Adj n)
    (sym : ∀ u v, a u v = a v u) (anchor left middle right : Fin n)
    (neighbors : Neighbors a anchor left middle right) :
    WitnessEquiv (CanonicalCycles large a)
      (RootedCycles (show 2 ≤ n by omega) (masked (permission anchor left right) a)) :=
  PairLocalExact.exactOnSource large _ a sym
    (one_orientation large a sym anchor left middle right neighbors)

theorem dropped_arcs {n : Nat} (anchor left right u v : Fin n) :
    (!permission anchor left right u v) = true ↔
      (u,v) = (left,anchor) ∨ (u,v) = (anchor,right) := by
  by_cases tail : u = anchor <;> by_cases head : v = anchor <;>
    simp [permission, AnchorArcMask.permission, tail, head, and_comm, or_comm]

theorem parameters {n : Nat} (a : Adj n) (sym : ∀ u v, a u v = a v u)
    (simple : ∀ u, a u u = false) (anchor left right : Fin n)
    (leftEdge : a anchor left = true) (rightEdge : a anchor right = true) :
    (HamiltonianBounds.arcs (masked (permission anchor left right) a)).length =
      2 * (FiniteGraphCounts.edges a).length - 2 := by
  let gone := [(left, anchor), (anchor, right)]
  have leftNe : left ≠ anchor := fun eq => by simp [eq, simple] at leftEdge
  have rightNe : right ≠ anchor := fun eq => by simp [eq, simple] at rightEdge
  have removed (x : Fin n × Fin n) :
      x ∈ (HamiltonianBounds.arcs a).filter (fun e => !permission anchor left right e.1 e.2) ↔
        x ∈ gone := by
    obtain ⟨u,v⟩ := x
    rw [List.mem_filter, dropped_arcs, PairLocalSizes.arc_mem]
    constructor
    · rintro ⟨_, hit⟩
      simpa [gone] using hit
    · intro hit
      have which : (u,v) = (left,anchor) ∨ (u,v) = (anchor,right) := by
        simpa [gone] using hit
      refine ⟨?_, which⟩
      rcases which with eq | eq <;> cases eq
      · exact ⟨leftNe, by rw [sym]; exact leftEdge⟩
      · exact ⟨rightNe.symm, rightEdge⟩
  have size := AnchorArcMask.masked_size (permission anchor left right) a gone
    (by simp [gone, leftNe]) removed
  rw [FiniteGraphCounts.doubled a sym, Nat.mul_comm] at size
  exact size

end NPFormal.DegreeThreeHamiltonian
