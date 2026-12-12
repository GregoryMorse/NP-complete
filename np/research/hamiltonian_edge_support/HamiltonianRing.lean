import HamiltonianPrefix

/- The labeled graph of a cyclic permutation has exactly its two rooted orientations. -/
namespace NPFormal.HamiltonianRing

open PermutationMatrix HamiltonianMatrix TraversalNeighbors TraversalSymmetry

def position {n : Nat} (p : Permutation n) (u : Fin n) : Fin n :=
  (select (vertices n) (fun i => p.val i == u) (by
    obtain ⟨i, hit⟩ := p.property.2 u
    exact ⟨i, beq_iff_eq.mpr hit⟩)).val

theorem position_val {n : Nat} (p : Permutation n) (u : Fin n) :
    p.val (position p u) = u :=
  eq_of_beq (select (vertices n) (fun i => p.val i == u) (by
    obtain ⟨i, hit⟩ := p.property.2 u
    exact ⟨i, beq_iff_eq.mpr hit⟩)).property

theorem position_at {n : Nat} (p : Permutation n) (i : Fin n) :
    position p (p.val i) = i :=
  p.property.1 _ _ (position_val p (p.val i))

def adjacent {n : Nat} (p : Permutation n) (u v : Fin n) : Bool :=
  (position p v == next (position p u)) || (position p u == next (position p v))

theorem symmetric {n : Nat} (p : Permutation n) (u v : Fin n) :
    adjacent p u v = adjacent p v u := by simp only [adjacent, Bool.or_comm]

theorem loopless {n : Nat} (large : 2 ≤ n) (p : Permutation n) (u : Fin n) :
    adjacent p u u = false := by
  apply Bool.eq_false_iff.mpr
  intro active
  have equal : position p u = next (position p u) := by
    simpa only [adjacent, Bool.or_self, beq_iff_eq] using active
  exact next_ne large _ equal.symm

theorem walks {n : Nat} (p : Permutation n) : Traversal (adjacent p) p.val := by
  intro i
  simp [adjacent, position_at]

theorem edges {n : Nat} (large : 2 ≤ n) (p : Permutation n) (u v : Fin n) :
    adjacent p u v = true ↔ position p v = next (position p u) ∨
      position p v = previous (position p u) := by
  simp only [adjacent, Bool.or_eq_true, beq_iff_eq]
  constructor
  · rintro (forward | back)
    · exact Or.inl forward
    · exact Or.inr (by rw [back, previous_next large])
  · rintro (forward | back)
    · exact Or.inl forward
    · exact Or.inr (by rw [back, next_previous large])

theorem all_from_zero {n : Nat} (large : 2 ≤ n) (P : Fin n → Prop)
    (start : P (zero n large)) (step : ∀ i, P i → P (next i)) : ∀ i, P i := by
  have indexed : ∀ k (bound : k < n), P ⟨k, bound⟩ := by
    intro k
    induction k with
    | zero => intro bound; exact start
    | succ k ih =>
      intro bound
      let i : Fin n := ⟨k, by omega⟩
      have nextEq : next i = ⟨k+1, bound⟩ := Fin.ext (HamiltonianPrefix.next_index i bound)
      exact nextEq ▸ (step i (ih i.isLt))
  intro i
  exact indexed i.val i.isLt

def Forward {n : Nat} (p q : Permutation n) : Prop :=
  ∀ i, position p (q.val (next i)) = next (position p (q.val i))

def Backward {n : Nat} (p q : Permutation n) : Prop :=
  ∀ i, position p (q.val (next i)) = previous (position p (q.val i))

theorem orientation {n : Nat} (large : 3 ≤ n) (p q : Permutation n)
    (travel : Traversal (adjacent p) q.val) : Forward p q ∨ Backward p q := by
  have short : 2 ≤ n := by omega
  let r := fun i => position p (q.val i)
  have noRepeat (i : Fin n) : r (next (next i)) ≠ r i := by
    intro same
    have sameVertices := congrArg p.val same
    simp only [r, position_val] at sameVertices
    exact next_next_ne large i (q.property.1 _ _ sameVertices)
  have step (i : Fin n) : r (next i) = next (r i) ∨ r (next i) = previous (r i) :=
    (edges short p _ _).mp (travel i)
  have keepForward (i : Fin n) (forward : r (next i) = next (r i)) :
      r (next (next i)) = next (r (next i)) := by
    rcases step (next i) with yes | no
    · exact yes
    · rw [forward, previous_next short] at no
      exact (noRepeat i no).elim
  have keepBackward (i : Fin n) (back : r (next i) = previous (r i)) :
      r (next (next i)) = previous (r (next i)) := by
    rcases step (next i) with no | yes
    · rw [back, next_previous short] at no
      exact (noRepeat i no).elim
    · exact yes
  rcases step (zero n short) with forward | backward
  · exact Or.inl (all_from_zero short (fun i => r (next i) = next (r i)) forward keepForward)
  · exact Or.inr (all_from_zero short (fun i => r (next i) = previous (r i)) backward keepBackward)

theorem reverse_forward {n : Nat} (large : 2 ≤ n) (p q : Permutation n)
    (back : Backward p q) : Forward p (reverse q) := by
  intro i
  have h := back (-(next i))
  rw [CyclicPositions.next_opposite_next large] at h
  change position p (q.val (-(next i))) = next (position p (q.val (-i)))
  rw [h, next_previous large]

theorem rooted_forward_unique {n : Nat} (large : 2 ≤ n) (p q r : Permutation n)
    (hq : Rooted large q.val) (hr : Rooted large r.val)
    (forwardQ : Forward p q) (forwardR : Forward p r) : q = r := by
  have origin : position p (q.val (zero n large)) = position p (r.val (zero n large)) :=
    congrArg (position p) (hq.trans hr.symm)
  have sides := all_from_zero large
    (fun i => position p (q.val i) = position p (r.val i)) origin (by
      intro i equal
      exact (forwardQ i).trans ((congrArg next equal).trans (forwardR i).symm))
  apply Subtype.ext
  funext i
  simpa only [position_val] using congrArg p.val (sides i)

def rooted {n : Nat} (large : 2 ≤ n) (p : Permutation n) : Permutation n :=
  rotate p (rootPosition large p)

theorem rooted_root {n : Nat} (large : 2 ≤ n) (p : Permutation n) :
    Rooted large (rooted large p).val :=
  rotated_root large p

theorem rooted_forward {n : Nat} (large : 2 ≤ n) (p : Permutation n) :
    Forward p (rooted large p) := by
  intro i
  let k := rootPosition large p
  change position p (p.val (next i + k)) = next (position p (p.val (i+k)))
  simp only [position_at, CyclicPositions.next_shift large]

theorem rooted_orientations {n : Nat} (large : 3 ≤ n) (p q : Permutation n)
    (rootQ : Rooted (by omega) q.val) (travel : Traversal (adjacent p) q.val) :
    q = rooted (by omega) p ∨ q = reverse (rooted (by omega) p) := by
  have short : 2 ≤ n := by omega
  rcases orientation large p q travel with forward | backward
  · exact Or.inl (rooted_forward_unique short p q _ rootQ (rooted_root short p)
      forward (rooted_forward short p))
  · have same := rooted_forward_unique short p (reverse q) (rooted short p)
      (reverse_rooted short q rootQ) (rooted_root short p)
      (reverse_forward short p q backward) (rooted_forward short p)
    exact Or.inr ((reverse_reverse q).symm.trans (congrArg reverse same))

theorem rotate_iff {n : Nat} (large : 2 ≤ n) (a : Fin n → Fin n → Bool)
    (p : Permutation n) (offset : Fin n) :
    Traversal a (rotate p offset).val ↔ Traversal a p.val := by
  refine ⟨?_, fun h => rotate_traversal large a p h offset⟩
  intro travel
  have back := rotate_traversal large a (rotate p offset) travel (-offset)
  simpa only [rotate_rotate, CyclicPositions.neg_add, rotate_zero large] using back

theorem reverse_iff {n : Nat} (large : 2 ≤ n) (a : Fin n → Fin n → Bool)
    (p : Permutation n) :
    Traversal a (reverse p).val ↔ Traversal (fun u v => a v u) p.val := by
  constructor
  · intro travel i
    have h := travel (-(next i))
    change a (p.val (-(-(next i)))) (p.val (-(next (-(next i))))) = true at h
    simpa only [CyclicPositions.next_opposite_next large, CyclicPositions.neg_neg] using h
  · intro travel i
    have h := travel (-(next i))
    change a (p.val (next (-(next i)))) (p.val (-(next i))) = true at h
    change a (p.val (-i)) (p.val (-(next i))) = true
    simpa only [CyclicPositions.next_opposite_next large] using h

theorem rooted_acceptance {n : Nat} (large : 2 ≤ n) (a : Fin n → Fin n → Bool)
    (p : Permutation n) :
    (Traversal a (rooted large p).val ↔ Traversal a p.val) ∧
    (Traversal a (reverse (rooted large p)).val ↔ Traversal a (reverse p).val) :=
  ⟨rotate_iff large a p (rootPosition large p),
   (reverse_iff large a (rooted large p)).trans
     ((rotate_iff large (fun u v => a v u) p (rootPosition large p)).trans (reverse_iff large a p).symm)⟩

end NPFormal.HamiltonianRing
