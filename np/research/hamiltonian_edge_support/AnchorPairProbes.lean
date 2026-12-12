import AnchorPairSizes

namespace NPFormal.AnchorPairProbes

open SupportedArcs PairLocalDecision PermutationMatrix HamiltonianMatrix
open TraversalSymmetry TraversalNeighbors AnchorPairContracts

def extend {n : Nat} (p : Permutation n) (anchor : Fin n) (row : List (Fin n)) : Adj n :=
  fun u v => HamiltonianRing.adjacent p u v ||
    decide ((u = anchor ∧ v ∈ row) ∨ (v = anchor ∧ u ∈ row))

theorem symmetric {n : Nat} (p : Permutation n) (anchor : Fin n) (row : List (Fin n)) :
    ∀ u v, extend p anchor row u v = extend p anchor row v u := by
  intro u v
  unfold extend
  rw [HamiltonianRing.symmetric p u v]
  simp only [or_comm]

theorem loopless {n : Nat} (large : 2 ≤ n) (p : Permutation n) (anchor : Fin n)
    (row : List (Fin n)) (off : anchor ∉ row) :
    ∀ u, extend p anchor row u u = false := by
  intro u
  by_cases eq : u = anchor <;> simp [extend, HamiltonianRing.loopless large, eq, off]

theorem ring_neighbors {n : Nat} (short : 2 ≤ n) (p : Permutation n) (i : Fin n) (v : Fin n) :
    HamiltonianRing.adjacent p (p.val i) v = true ↔ v = p.val (next i) ∨ v = p.val (previous i) := by
  rw [HamiltonianRing.edges short, HamiltonianRing.position_at]
  constructor
  · intro sides
    exact sides.imp
      (fun h => (HamiltonianRing.position_val p v).symm.trans (congrArg p.val h))
      (fun h => (HamiltonianRing.position_val p v).symm.trans (congrArg p.val h))
  · rintro (eq | eq) <;> rw [eq, HamiltonianRing.position_at] <;> simp

theorem at_anchor {n : Nat} (short : 2 ≤ n) (p : Permutation n) (anchor x y : Fin n)
    (i : Fin n) (atA : p.val i = anchor) (nextX : p.val (next i) = x)
    (prevY : p.val (previous i) = y) (row : List (Fin n)) (mx : x ∈ row) (my : y ∈ row) :
    ∀ v, v ∈ row ↔ extend p anchor row anchor v = true := by
  intro v
  have base : HamiltonianRing.adjacent p anchor v = true ↔ v = x ∨ v = y := by
    rw [← atA, ring_neighbors short, nextX, prevY]
  constructor
  · intro member
    simp [extend, member]
  · intro live
    have choices : HamiltonianRing.adjacent p anchor v = true ∨
        (v ∈ row ∨ (v = anchor ∧ anchor ∈ row)) := by
      simpa only [extend, Bool.or_eq_true, decide_eq_true_eq, true_and] using live
    rcases choices with old | mem | ⟨eq,mem⟩
    · rcases base.mp old with rfl | rfl
      · exact mx
      · exact my
    · exact mem
    · simpa only [eq] using mem

theorem same_tours {n : Nat} (large : 3 ≤ n) (p q : Permutation n) (anchor x y : Fin n)
    (i : Fin n) (atA : p.val i = anchor) (nextX : p.val (next i) = x)
    (prevY : p.val (previous i) = y) (row : List (Fin n))
    (off : anchor ∉ row) (mx : x ∈ row) (my : y ∈ row) (xy : x ≠ y) :
    Traversal (extend p anchor row) q.val ↔ Traversal (HamiltonianRing.adjacent p) q.val := by
  have short : 2 ≤ n := by omega
  have base v : HamiltonianRing.adjacent p anchor v = true ↔ v = x ∨ v = y := by
    rw [← atA, ring_neighbors short, nextX, prevY]
  constructor
  · intro walk
    obtain ⟨j,atQ⟩ := q.property.2 anchor
    have pin (z : Fin n) (member : z ∈ row) (side : z = x ∨ z = y) :
        q.val (next j) = z ∨ q.val (previous j) = z := by
      have without : z ≠ anchor := fun eq => off (eq ▸ member)
      have old : HamiltonianRing.adjacent p z anchor = true := by
        rw [HamiltonianRing.symmetric p z anchor]
        exact (base z).mpr side
      let place := HamiltonianRing.position p z
      have atZ : p.val place = z := HamiltonianRing.position_val p z
      have loc (v : Fin n) :
          extend p anchor row z v = true ↔ v = p.val (next place) ∨ v = p.val (previous place) := by
        have same : extend p anchor row z v = HamiltonianRing.adjacent p z v := by
          by_cases head : v = anchor <;> simp [extend, without, head, old]
        rw [same, ← atZ, ring_neighbors short]
      have oneSide : anchor = p.val (next place) ∨ anchor = p.val (previous place) := by
        apply (loc anchor).mp
        simp [extend, old]
      rcases oneSide with f | b
      · exact forced_incidence large _ (symmetric p anchor row) q walk z anchor (p.val (previous place)) (by
          intro v e
          simpa only [← f] using (loc v).mp e) j atQ
      · exact forced_incidence large _ (symmetric p anchor row) q walk z anchor (p.val (next place)) (by
          intro v e
          simpa only [← b, or_comm] using (loc v).mp e) j atQ
    have hitX := pin x mx (Or.inl rfl)
    have hitY := pin y my (Or.inr rfl)
    have both : (q.val (next j) = x ∧ q.val (previous j) = y) ∨
        (q.val (next j) = y ∧ q.val (previous j) = x) := by
      rcases hitX with f | b <;> rcases hitY with ff | bb
      · exact (xy (f.symm.trans ff)).elim
      · exact Or.inl ⟨f,bb⟩
      · exact Or.inr ⟨ff,b⟩
      · exact (xy (b.symm.trans bb)).elim
    intro k
    by_cases tail : q.val k = anchor
    · have eq := q.property.1 _ _ (tail.trans atQ.symm)
      subst k
      rw [atQ]
      exact (base _).mpr (both.elim (fun h => Or.inl h.1) (fun h => Or.inr h.1))
    · by_cases head : q.val (next k) = anchor
      · have eq := q.property.1 _ _ (head.trans atQ.symm)
        have eqPrev := congrArg previous eq
        rw [previous_next short] at eqPrev
        rw [head, eqPrev, HamiltonianRing.symmetric p]
        exact (base _).mpr (both.elim (fun h => Or.inr h.2) (fun h => Or.inl h.2))
      · simpa [extend, tail, head] using walk k
  · intro walk k
    simp [extend, walk k]

theorem ring_for_pair {n : Nat} (large : 3 ≤ n) (anchor x y : Fin n)
    (xa : x ≠ anchor) (ya : y ≠ anchor) (xy : x ≠ y) :
    ∃ (p : Permutation n) (i : Fin n), p.val i = anchor ∧ p.val (next i) = x ∧
      p.val (previous i) = y := by
  let row := [y,anchor,x]
  have unique : row.Nodup := by simp [row, ya, xy.symm, xa.symm]
  let p := HamiltonianPrefix.order row unique
  let i : Fin n := ⟨1,by omega⟩
  let zero : Fin n := ⟨0,by omega⟩
  let two : Fin n := ⟨2,by omega⟩
  have short : 2 ≤ n := by omega
  have nextOne : next i = two := Fin.ext (HamiltonianPrefix.next_index i (by
    change 1 + 1 < n
    omega))
  have nextZero : next zero = i := Fin.ext (HamiltonianPrefix.next_index zero (by
    change 0 + 1 < n
    omega))
  have prevOne : previous i = zero := by rw [← nextZero, previous_next short]
  refine ⟨p, i, ?_, ?_, ?_⟩
  · exact HamiltonianPrefix.order_prefix row unique i (by change 1 < 3; decide)
  · rw [nextOne]
    exact HamiltonianPrefix.order_prefix row unique two (by change 2 < 3; decide)
  · rw [prevOne]
    exact HamiltonianPrefix.order_prefix row unique zero (by change 0 < 3; decide)

end NPFormal.AnchorPairProbes
