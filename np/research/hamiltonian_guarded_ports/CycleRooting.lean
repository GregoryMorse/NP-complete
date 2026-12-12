import NPFormal.TraversalSymmetry

namespace NPFormal.CycleRooting

open PermutationMatrix HamiltonianMatrix TraversalSymmetry

def position {n : Nat} (vertex : Fin n) (p : Permutation n) : Fin n :=
  (select (vertices n) (fun i => p.val i == vertex) (by
    obtain ⟨i, hit⟩ := p.property.2 vertex
    exact ⟨i, beq_iff_eq.mpr hit⟩)).val

theorem position_hit {n : Nat} (v : Fin n) (p : Permutation n) :
    p.val (position v p) = v :=
  eq_of_beq (select (vertices n) (fun i => p.val i == v) (by
    obtain ⟨i, hit⟩ := p.property.2 v
    exact ⟨i, beq_iff_eq.mpr hit⟩)).property

theorem position_unique {n : Nat} (v : Fin n) (p : Permutation n) (i : Fin n)
    (hit : p.val i = v) : position v p = i :=
  p.property.1 _ _ ((position_hit v p).trans hit.symm)

theorem rotate_at_zero {n : Nat} (large : 2 ≤ n) (p : Permutation n) (i : Fin n) :
    (rotate p i).val (zero n large) = p.val i := by
  change p.val (CyclicPositions.zero n (by omega) + i) = _
  rw [CyclicPositions.zero_add]

def reroot {n : Nat} (vertex : Fin n) (p : Permutation n) : Permutation n :=
  rotate p (position vertex p)

theorem reroot_at {n : Nat} (large : 2 ≤ n) (v : Fin n) (p : Permutation n) :
    (reroot v p).val (zero n large) = v :=
  (rotate_at_zero large p (position v p)).trans (position_hit v p)

theorem reroot_fixed {n : Nat} (large : 2 ≤ n) (v : Fin n) (p : Permutation n)
    (rooted : p.val (zero n large) = v) : reroot v p = p := by
  rw [reroot, position_unique v p _ rooted]
  exact rotate_zero large p

theorem reroot_rotate {n : Nat} (large : 2 ≤ n) (v : Fin n) (p : Permutation n) (i : Fin n) :
    reroot v (rotate p i) = reroot v p := by
  have root := reroot_at large v (rotate p i)
  unfold reroot at root ⊢
  rw [rotate_rotate] at root ⊢
  have hit := (rotate_at_zero large p _).symm.trans root
  exact congrArg (rotate p) (position_unique v p _ hit).symm

theorem reverse_rotate {n : Nat} (p : Permutation n) (offset : Fin n) :
    reverse (rotate p offset) = rotate (reverse p) (-offset) := by
  apply Subtype.ext
  funext j
  change p.val ((-j) + offset) = p.val (-(j + (-offset)))
  apply congrArg p.val
  open CyclicPositions in
    have cancel : ((-j) + offset) + (j + (-offset)) = zero n (Nat.zero_lt_of_lt j.isLt) := by
      rw [add_assoc (-j) offset _, ← add_assoc offset j _, add_comm offset j,
        add_assoc j offset _, add_neg offset, add_zero, neg_add]
    exact add_right_cancel _ _ _ (cancel.trans (neg_add (j + (-offset))).symm)

theorem reroot_reverse {n : Nat} (v : Fin n) (p : Permutation n) :
    reroot v (reverse p) = reverse (reroot v p) := by
  have offset : position v (reverse p) = -position v p := by
    apply position_unique
    change p.val (-(-position v p)) = v
    rw [CyclicPositions.neg_neg]
    exact position_hit v p
  simp only [reroot, offset, reverse_rotate]

private instance orientationDecidable {n : Nat} (large : 2 ≤ n) (p : Permutation n) :
    Decidable (Oriented large p.val) :=
  inferInstanceAs (Decidable (_ < _))

def orient {n : Nat} (large : 3 ≤ n) (p : Permutation n) : Permutation n :=
  if Oriented (by omega) p.val then p else reverse p

theorem orient_canonical {n : Nat} (large : 3 ≤ n) (p : Permutation n) :
    Oriented (by omega) (orient large p).val := by
  unfold orient
  split
  · assumption
  · exact (reverse_orientation large p).mpr (by assumption)

theorem orient_root {n : Nat} (large : 3 ≤ n) (p : Permutation n) :
    (orient large p).val (zero n (by omega)) = p.val (zero n (by omega)) := by
  unfold orient
  split
  · rfl
  · change p.val (-CyclicPositions.zero n (by omega)) = p.val (CyclicPositions.zero n (by omega))
    rw [CyclicPositions.neg_zero]

theorem orient_reverse {n : Nat} (large : 3 ≤ n) (p : Permutation n) :
    orient large (reverse p) = orient large p := by
  by_cases good : Oriented (by omega : 2 ≤ n) p.val
  · have opposite : ¬Oriented (by omega : 2 ≤ n) (reverse p).val :=
      fun contrary => (reverse_orientation large p).mp contrary good
    simp only [orient, ite_eq_right opposite, ite_eq_left good, reverse_reverse]
  · have opposite := (reverse_orientation large p).mpr good
    simp only [orient, ite_eq_left opposite, ite_eq_right good]

def normalize {n : Nat} (large : 3 ≤ n) (v : Fin n) (p : Permutation n) : Permutation n :=
  orient large (reroot v p)

theorem normalize_rotate {n : Nat} (large : 3 ≤ n) (v : Fin n) (p : Permutation n) (i : Fin n) :
    normalize large v (rotate p i) = normalize large v p := by
  simp only [normalize, reroot_rotate (by omega : 2 ≤ n)]

theorem normalize_reverse {n : Nat} (large : 3 ≤ n) (v : Fin n) (p : Permutation n) :
    normalize large v (reverse p) = normalize large v p := by
  simp only [normalize, reroot_reverse, orient_reverse]

theorem normalize_twice {n : Nat} (large : 3 ≤ n) (u v : Fin n) (p : Permutation n) :
    normalize large u (normalize large v p) = normalize large u p := by
  change normalize large u (orient large (rotate p (position v p))) = _
  by_cases good : Oriented (by omega : 2 ≤ n) (rotate p (position v p)).val
  · simp only [orient, ite_eq_left good, normalize_rotate]
  · simp only [orient, ite_eq_right good, normalize_reverse, normalize_rotate]

theorem normalize_fixed {n : Nat} (large : 3 ≤ n) (v : Fin n) (p : Permutation n)
    (rooted : p.val (zero n (by omega)) = v) (good : Oriented (by omega) p.val) :
    normalize large v p = p := by
  simp only [normalize, reroot_fixed (by omega : 2 ≤ n) v p rooted, orient, ite_eq_left good]

theorem normalize_traversal {n : Nat} (large : 3 ≤ n) (adj : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adj u v = adj v u) (v : Fin n) (p : Permutation n)
    (valid : Traversal adj p.val) : Traversal adj (normalize large v p).val := by
  have rotated := rotate_traversal (by omega : 2 ≤ n) adj p valid (position v p)
  unfold normalize orient
  split
  · exact rotated
  · exact reverse_traversal (by omega) adj symmetric (reroot v p) rotated

abbrev CanonicalAt {n : Nat} (large : 3 ≤ n) (adj : Fin n → Fin n → Bool) (v : Fin n) :=
  {p : Permutation n // Traversal adj p.val ∧ p.val (zero n (by omega)) = v ∧
    Oriented (by omega) p.val}

def atVertex {n : Nat} (large : 3 ≤ n) (adj : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adj u v = adj v u) (v : Fin n) (p : Permutation n)
    (valid : Traversal adj p.val) : CanonicalAt large adj v :=
  ⟨normalize large v p, normalize_traversal large adj symmetric v p valid,
    (orient_root large (reroot v p)).trans (reroot_at (by omega) v p),
    orient_canonical large (reroot v p)⟩

/-- Changing the anchor preserves the public convention of one witness per unoriented cycle. -/
def atVertexWitnesses {n : Nat} (large : 3 ≤ n) (adj : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adj u v = adj v u) (u v : Fin n) :
    WitnessEquiv (CanonicalAt large adj u) (CanonicalAt large adj v) where
  encode p := atVertex large adj symmetric v p.val p.property.1
  decode p := atVertex large adj symmetric u p.val p.property.1
  decode_encode p := Subtype.ext ((normalize_twice large u v p.val).trans
    (normalize_fixed large u p.val p.property.2.1 p.property.2.2))
  encode_decode p := Subtype.ext ((normalize_twice large v u p.val).trans
    (normalize_fixed large v p.val p.property.2.1 p.property.2.2))

def canonicalAtWitnesses {n : Nat} (large : 3 ≤ n) (adj : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adj u v = adj v u) (v : Fin n) :
    WitnessEquiv (CanonicalCycles large adj) (CanonicalAt large adj v) :=
  let atZero : WitnessEquiv (CanonicalCycles large adj) (CanonicalAt large adj (zero n (by omega))) :=
    { encode := fun p => ⟨p.val.val, p.val.property.2, p.val.property.1, p.property⟩
      decode := fun p => ⟨⟨p.val, p.property.2.1, p.property.1⟩, p.property.2.2⟩
      decode_encode := fun _ => rfl
      encode_decode := fun _ => rfl }
  atZero.trans (atVertexWitnesses large adj symmetric _ v)

end NPFormal.CycleRooting
