import LastPermutation
import NPFormal.Hamiltonian.PathCycleSemantics

set_option autoImplicit false

namespace NPFormal.FreshLastCycle

open HamiltonianMatrix PermutationMatrix

/-- Add a fresh largest label while preserving the old labels verbatim. -/
def adjacent {n : Nat} (base : Fin n → Fin n → Bool) (outgoing incoming : Fin n → Bool) :
    Fin (n+1) → Fin (n+1) → Bool :=
  Fin.lastCases (Fin.lastCases false outgoing)
    (fun u => Fin.lastCases (incoming u) (base u))

theorem old_arc {n : Nat} (base : Fin n → Fin n → Bool) (outgoing incoming : Fin n → Bool)
    (u v : Fin n) : adjacent base outgoing incoming u.castSucc v.castSucc = base u v := by
  simp [adjacent]

theorem out_arc {n : Nat} (base : Fin n → Fin n → Bool) (outgoing incoming : Fin n → Bool)
    (v : Fin n) : adjacent base outgoing incoming (Fin.last n) v.castSucc = outgoing v := by
  simp [adjacent]

theorem in_arc {n : Nat} (base : Fin n → Fin n → Bool) (outgoing incoming : Fin n → Bool)
    (u : Fin n) : adjacent base outgoing incoming u.castSucc (Fin.last n) = incoming u := by
  simp [adjacent]

private theorem after_last {n : Nat} (positive : 0 < n) :
    next (Fin.last n) = (PathCycleSemantics.head n positive).castSucc := by
  apply Fin.ext
  change (n+1)%(n+1)=0
  exact Nat.mod_self _

private theorem after_tail {n : Nat} (positive : 0 < n) :
    next (PathCycleSemantics.tail n positive).castSucc = Fin.last n := by
  apply Fin.ext
  change (n-1+1)%(n+1)=n
  rw [show n-1+1=n by omega]
  exact Nat.mod_eq_of_lt (by omega)

private theorem after_cast {n : Nat} (i j : Fin n) (step : j.val = i.val+1) :
    next i.castSucc = j.castSucc := by
  apply Fin.ext
  change (i.val+1)%(n+1)=j.val
  rw [← step,Nat.mod_eq_of_lt (by have bound := j.isLt; omega)]

theorem traversal_iff {n : Nat} (positive : 0 < n) (base : Fin n → Fin n → Bool)
    (outgoing incoming : Fin n → Bool) (p : Permutation n) :
    Traversal (adjacent base outgoing incoming) ((LastPermutation.witnesses n).encode p).val.val ↔
      PathCycleSemantics.steps base p ∧ PathCycleSemantics.rootOK positive outgoing incoming p := by
  let joined := (LastPermutation.witnesses n).encode p
  have finalLabel : joined.val.val (Fin.last n) = Fin.last n := joined.property
  have oldLabel (i : Fin n) : joined.val.val i.castSucc = (p.val i).castSucc :=
    LastPermutation.encode_cast p i
  change Traversal (adjacent base outgoing incoming) joined.val.val ↔ _
  constructor
  · intro tour
    refine ⟨?_,?_,?_⟩
    · intro i j step
      have arc := tour i.castSucc
      rwa [after_cast i j step, oldLabel, oldLabel, old_arc] at arc
    · have arc := tour (Fin.last n)
      rwa [after_last positive, finalLabel, oldLabel, out_arc] at arc
    · have arc := tour (PathCycleSemantics.tail n positive).castSucc
      rwa [after_tail positive, oldLabel, finalLabel, in_arc] at arc
  · rintro ⟨walk,fromRoot,toRoot⟩ pos
    refine Fin.lastCases ?_ (fun i => ?_) pos
    · rwa [after_last positive, finalLabel, oldLabel, out_arc]
    · by_cases before : i.val+1<n
      · let j : Fin n := ⟨i.val+1,before⟩
        rw [after_cast i j rfl, oldLabel, oldLabel, old_arc]
        exact walk i j rfl
      · have tail : i = PathCycleSemantics.tail n positive := by
          apply Fin.ext
          change i.val=n-1
          have bound := i.isLt
          omega
        rw [tail, after_tail positive, oldLabel, finalLabel, in_arc]
        exact toRoot

abbrev AttachedPaths {n : Nat} (positive : 0 < n) (base : Fin n → Fin n → Bool)
    (outgoing incoming : Fin n → Bool) :=
  {p : Permutation n // PathCycleSemantics.steps base p ∧
    PathCycleSemantics.rootOK positive outgoing incoming p}

abbrev LastCycles {n : Nat} (a : Fin (n+1) → Fin (n+1) → Bool) :=
  {p : LastPermutation.FixedLast n // Traversal a p.val.val}

def witnesses {n : Nat} (positive : 0 < n) (base : Fin n → Fin n → Bool)
    (outgoing incoming : Fin n → Bool) :
    WitnessEquiv (AttachedPaths positive base outgoing incoming) (LastCycles (adjacent base outgoing incoming)) :=
  (LastPermutation.witnesses n).restrict _ _
    (fun p => (traversal_iff positive base outgoing incoming p).symm)

end NPFormal.FreshLastCycle
