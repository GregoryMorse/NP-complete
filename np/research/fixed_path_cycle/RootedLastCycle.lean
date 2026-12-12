import FreshLastCycle
import SeamRotation

set_option autoImplicit false

namespace NPFormal.RootedLastCycle

open HamiltonianMatrix PermutationMatrix TraversalSymmetry

private theorem anchor_step {n : Nat} (positive : 0 < n) :
    Fin.last n + first (n+1) (by omega) = zero (n+1) (by omega) := by
  have tail : Fin.last n = last (n+1) (by omega) := Fin.ext (by change n=n+1-1; omega)
  rw [tail,SeamRotation.last_add_first (by omega : 2 ≤ n+1)]

private def putLast {n : Nat} (positive : 0 < n) (p : Permutation (n+1)) :
    LastPermutation.FixedLast n := by
  let rear := Fin.last n
  let next := first (n+1) (by omega)
  let anchored := CycleRooting.reroot rear p
  refine ⟨rotate anchored next,?_⟩
  change anchored.val (rear+next) = rear
  have step : rear+next = zero (n+1) (by omega) := anchor_step positive
  rw [step]
  exact CycleRooting.reroot_at (by omega) rear p

private theorem putLast_fixed {n : Nat} (positive : 0 < n) (p : LastPermutation.FixedLast n) :
    putLast positive p.val = p := by
  apply Subtype.ext
  change rotate (rotate p.val (CycleRooting.position (Fin.last n) p.val)) (first (n+1) (by omega)) = p.val
  rw [CycleRooting.position_unique (Fin.last n) p.val _ p.property,rotate_rotate,
    CyclicPositions.add_comm (first (n+1) (by omega)) (Fin.last n),anchor_step positive]
  exact rotate_zero (by omega) p.val

/-- Rotate from the append-last convention to the public directed convention.
The inverse rotates to the successor of the fresh largest label. -/
def witnesses {n : Nat} (positive : 0 < n) (a : Fin (n+1) → Fin (n+1) → Bool) :
    WitnessEquiv (FreshLastCycle.LastCycles a) (RootedCycles (by omega) a) where
  encode p := ⟨CycleRooting.reroot (zero (n+1) (by omega)) p.val.val,
    CycleRooting.reroot_at (by omega) _ p.val.val,
    rotate_traversal (by omega) a p.val.val p.property _⟩
  decode p := ⟨putLast positive p.val,
    rotate_traversal (by omega) a _ (rotate_traversal (by omega) a p.val p.property.2 _) _⟩
  decode_encode p := Subtype.ext (Subtype.ext (by
    change rotate (CycleRooting.reroot (Fin.last n)
      (rotate p.val.val (CycleRooting.position (zero (n+1) (by omega)) p.val.val)))
      (first (n+1) (by omega)) = p.val.val
    rw [CycleRooting.reroot_rotate (by omega)]
    exact congrArg (fun q : LastPermutation.FixedLast n => q.val) (putLast_fixed positive p.val)))
  encode_decode p := Subtype.ext (by
    change CycleRooting.reroot (zero (n+1) (by omega))
      (rotate (CycleRooting.reroot (Fin.last n) p.val) (first (n+1) (by omega))) = p.val
    rw [CycleRooting.reroot_rotate (by omega)]
    change CycleRooting.reroot (zero (n+1) (by omega))
      (rotate p.val (CycleRooting.position (Fin.last n) p.val)) = p.val
    rw [CycleRooting.reroot_rotate (by omega),CycleRooting.reroot_fixed (by omega) _ _ p.property.1])

end NPFormal.RootedLastCycle
