import CycleRooting

set_option autoImplicit false

namespace NPFormal.PinPermutation

open PermutationMatrix TraversalSymmetry

private def swap {n : Nat} (i j k : Fin n) : Fin n :=
  if k = i then j else if k = j then i else k

private theorem swap_left {n : Nat} (i j : Fin n) : swap i j i = j := by simp [swap]

private theorem swap_right {n : Nat} (i j : Fin n) : swap i j j = i := by
  by_cases same : i = j
  · simp [swap,same]
  · simp [swap,Ne.symm same]

private theorem swap_twice {n : Nat} (i j k : Fin n) : swap i j (swap i j k) = k := by
  by_cases first : k = i
  · subst k
    rw [swap_left,swap_right]
  · by_cases last : k = j
    · subst k
      rw [swap_right,swap_left]
    · simp [swap,first,last]

private def transpose {n : Nat} (i j : Fin n) : WitnessEquiv (Fin n) (Fin n) :=
  ⟨swap i j,swap i j,swap_twice i j,swap_twice i j⟩

def identity (n : Nat) : Permutation n :=
  ⟨id,fun _ _ same => same,fun u => ⟨u,rfl⟩⟩

/-- Put a vertex at a position by exchanging it with the current occupant. -/
def place {n : Nat} (p : Permutation n) (pos v : Fin n) : Permutation n :=
  reindex p (transpose pos (CycleRooting.position v p))

theorem place_hit {n : Nat} (p : Permutation n) (pos v : Fin n) :
    (place p pos v).val pos = v := by
  change p.val (swap pos (CycleRooting.position v p) pos) = v
  rw [swap_left,CycleRooting.position_hit]

theorem place_keep {n : Nat} (p : Permutation n) (pos v k : Fin n)
    (apart : k ≠ pos) (different : p.val k ≠ v) : (place p pos v).val k = p.val k := by
  have untouched : k ≠ CycleRooting.position v p := by
    intro same
    exact different ((congrArg p.val same).trans (CycleRooting.position_hit v p))
  change p.val (swap pos (CycleRooting.position v p) k) = p.val k
  simp [swap,apart,untouched]

end NPFormal.PinPermutation
