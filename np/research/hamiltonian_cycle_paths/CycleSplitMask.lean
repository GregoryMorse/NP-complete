import DirectedCyclePaths
import CycleRooting
import PairLocalBidirection

namespace NPFormal.CycleSplitMask

open PermutationMatrix HamiltonianMatrix TraversalSymmetry SupportedArcs

def masked {n : Nat} (mask source : Adj n) : Adj n := fun u v => mask u v && source u v

def PreservesDecision {n : Nat} (large : 2 ≤ n) (mask : Adj n) : Prop :=
  ∀ source : Adj n, (∀ v, source v v = false) →
    (Nonempty (DirectedCyclePaths.PositivePaths large source) ↔
      Nonempty (DirectedCyclePaths.PositivePaths large (masked mask source)))

private def ring {n : Nat} (p : Permutation n) : Adj n :=
  fun u v => p.val (next (CycleRooting.position u p)) == v

private theorem ring_loopless {n : Nat} (large : 2 ≤ n) (p : Permutation n) (u : Fin n) :
    ring p u u = false := by
  cases edge : ring p u u
  · rfl
  · have same : p.val (next (CycleRooting.position u p)) = u := eq_of_beq edge
    have collision := p.property.1 _ _ (same.trans (CycleRooting.position_hit u p).symm)
    exact (HamiltonianMatrix.next_ne large _ collision).elim

private theorem ring_walk {n : Nat} (p : Permutation n) : Traversal (ring p) p.val := by
  intro i
  unfold ring
  rw [CycleRooting.position_unique (p.val i) p i rfl]
  simp

/-- A fixed mask that is correct for every source must retain every off-diagonal arc. -/
theorem must_keep {n : Nat} (large : 2 ≤ n) (mask : Adj n) (correct : PreservesDecision large mask)
    (inventory : Enumeration (RootedCycles large (PairLocalBidirection.completeAdj n)))
    (u v : Fin n) (different : u ≠ v) : mask u v = true := by
  obtain ⟨complete,i,atU,atV⟩ := (support_iff inventory u v).mp
    (PairLocalBidirection.complete_support large u v different inventory)
  let p := complete.val
  let probe : RootedCycles large (ring p) := ⟨p,complete.property.1,ring_walk p⟩
  have full : Nonempty (DirectedCyclePaths.PositivePaths large (ring p)) :=
    ⟨(DirectedCyclePaths.positiveWitnesses large (ring p)).encode probe⟩
  obtain ⟨maskedPath⟩ := (correct (ring p) (ring_loopless large p)).mp full
  let tour := (DirectedCyclePaths.positiveWitnesses large (masked mask (ring p))).decode maskedPath
  obtain ⟨j,hit⟩ := tour.val.property.2 u
  have exits := tour.property.2 j
  rw [hit] at exits
  have parts : mask u (tour.val.val (next j)) = true ∧ ring p u (tour.val.val (next j)) = true := by
    simpa only [masked, Bool.and_eq_true] using exits
  obtain ⟨permitted,original⟩ := parts
  have expected : p.val (next (CycleRooting.position u p)) = v := by
    rw [CycleRooting.position_unique u p i atU]
    exact atV
  have only : p.val (next (CycleRooting.position u p)) = tour.val.val (next j) :=
    eq_of_beq original
  simpa only [only.symm.trans expected] using permitted

theorem source_unchanged {n : Nat} (large : 2 ≤ n) (mask : Adj n) (correct : PreservesDecision large mask)
    (inventory : Enumeration (RootedCycles large (PairLocalBidirection.completeAdj n)))
    (source : Adj n) (simple : ∀ v, source v v = false) : masked mask source = source := by
  funext u v
  cases present : source u v
  · simp [masked,present]
  · have off : u ≠ v := by
      intro same
      subst v
      rw [simple] at present
      contradiction
    simp [masked,present,must_keep large mask correct inventory u v off]

theorem output_unchanged {n : Nat} (large : 2 ≤ n) (mask : Adj n) (correct : PreservesDecision large mask)
    (inventory : Enumeration (RootedCycles large (PairLocalBidirection.completeAdj n)))
    (source : Adj n) (simple : ∀ v, source v v = false) :
    DirectedCyclePaths.adjacent large (masked mask source) = DirectedCyclePaths.adjacent large source :=
  congrArg (DirectedCyclePaths.adjacent large) (source_unchanged large mask correct inventory source simple)

end NPFormal.CycleSplitMask
