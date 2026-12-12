import CycleRooting

namespace NPFormal.SeamRotation

open PermutationMatrix HamiltonianMatrix TraversalSymmetry

theorem last_add_first {n : Nat} (large : 2 ≤ n) :
    last n large + first n large = zero n large := by
  apply Fin.ext
  change (n-1+1)%n = 0
  rw [show n-1+1=n by omega, Nat.mod_self]

theorem neg_first {n : Nat} (large : 2 ≤ n) : -(first n large) = last n large := by
  apply CyclicPositions.add_right_cancel _ _ (first n large)
  rw [CyclicPositions.neg_add, last_add_first large]
  rfl

abbrev AcrossSeam {n : Nat} (large : 2 ≤ n) (adj : Fin n → Fin n → Bool) :=
  {p : Permutation n // Rooted large p.val ∧ p.val (first n large) = first n large ∧ Traversal adj p.val}

def EndLabels {n : Nat} (large : 2 ≤ n) (p : Permutation n) : Prop :=
  p.val (zero n large) = first n large ∧ p.val (last n large) = zero n large

abbrev RotatedCycles {n : Nat} (large : 2 ≤ n) (adj : Fin n → Fin n → Bool) :=
  {p : Permutation n // EndLabels large p ∧ Traversal adj p.val}

/-- Rotate past the first seam edge so that it becomes the wrap edge. -/
def witnesses {n : Nat} (large : 2 ≤ n) (adj : Fin n → Fin n → Bool) :
    WitnessEquiv (AcrossSeam large adj) (RotatedCycles large adj) where
  encode p := ⟨rotate p.val (first n large), by
    constructor
    · exact (CycleRooting.rotate_at_zero large p.val (first n large)).trans p.property.2.1
    · change p.val.val (last n large + first n large) = zero n large
      rw [last_add_first large]
      exact p.property.1
    , rotate_traversal large adj p.val p.property.2.2 _⟩
  decode p := ⟨rotate p.val (-(first n large)), by
    rw [neg_first large]
    exact (CycleRooting.rotate_at_zero large p.val (last n large)).trans p.property.1.2
    , by
      change p.val.val (first n large + (-(first n large))) = first n large
      rw [CyclicPositions.add_neg]
      exact p.property.1.1
    , rotate_traversal large adj p.val p.property.2 _⟩
  decode_encode p := Subtype.ext (by
    change rotate (rotate p.val (first n large)) (-(first n large)) = p.val
    rw [rotate_rotate, CyclicPositions.neg_add, rotate_zero large])
  encode_decode p := Subtype.ext (by
    change rotate (rotate p.val (-(first n large))) (first n large) = p.val
    rw [rotate_rotate, CyclicPositions.add_neg, rotate_zero large])

end NPFormal.SeamRotation
