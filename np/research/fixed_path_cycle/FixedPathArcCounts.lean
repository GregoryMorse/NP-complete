import FixedPathArcMinimum
import NPFormal.Hamiltonian.PathCycleCosts

set_option autoImplicit false

namespace NPFormal.FixedPathArcCounts

open HamiltonianBounds FiniteGraphCounts

private def shift {n : Nat} (positive : 0 < n) :
    WitnessEquiv (Fin (n+1)) (Fin (n+1)) :=
  CyclicPositions.shift (HamiltonianMatrix.first (n+1) (by omega))

private theorem last_shift {n : Nat} (positive : 0 < n) : (shift positive).encode (Fin.last n) = 0 := by
  apply Fin.ext
  change (n+1)%(n+1) = 0
  exact Nat.mod_self _

private theorem old_shift {n : Nat} (positive : 0 < n) (u : Fin n) :
    (shift positive).encode u.castSucc = u.succ := by
  apply Fin.ext
  change (u.val+1)%(n+1) = u.val+1
  exact Nat.mod_eq_of_lt (by have bound := u.isLt; omega)

private theorem transport {n : Nat} (positive : 0 < n) (a : Fin n → Fin n → Bool)
    (outgoing incoming : Fin n → Bool) (u v : Fin (n+1)) :
    FreshLastCycle.adjacent a outgoing incoming u v =
      PathCycleSemantics.attachment a outgoing incoming ((shift positive).encode u) ((shift positive).encode v) := by
  refine Fin.lastCases ?_ (fun u' => ?_) u <;> refine Fin.lastCases ?_ (fun v' => ?_) v
  all_goals simp [old_shift,last_shift,FreshLastCycle.adjacent,PathCycleSemantics.attachment]

private theorem label_invariant {n : Nat} (positive : 0 < n) (a : Fin n → Fin n → Bool)
    (outgoing incoming : Fin n → Bool) :
    (arcs (FreshLastCycle.adjacent a outgoing incoming)).length =
      (arcs (PathCycleSemantics.attachment a outgoing incoming)).length := by
  classical
  let base := (shift positive).product (shift positive)
  let right := PathCycleSemantics.attachment a outgoing incoming
  let codec : WitnessEquiv (Arc (FreshLastCycle.adjacent a outgoing incoming)) (Arc right) :=
    base.restrict _ _ (by
      rintro ⟨u,v⟩
      change (u ≠ v ∧ FreshLastCycle.adjacent a outgoing incoming u v = true) ↔
        ((shift positive).encode u ≠ (shift positive).encode v ∧
          right ((shift positive).encode u) ((shift positive).encode v) = true)
      rw [transport positive a outgoing incoming u v]
      exact ⟨fun h => ⟨fun same => h.1 ((shift positive).encode_injective same),h.2⟩,
             fun h => ⟨fun same => h.1 (congrArg (shift positive).encode same),h.2⟩⟩)
  letI : BEq (Arc right) := ⟨fun x y => decide (x=y)⟩
  letI : LawfulBEq (Arc right) := {eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _}
  have size := witness_count_eq codec (arcEnumeration _) (arcEnumeration _)
  simpa only [arcEnumeration_length] using size

private theorem singleton_size {n : Nat} (v : Fin n) :
    PathCycleSemantics.maskSize (fun u => u == v) = 1 := by
  let selected := (List.finRange n).filter (fun u => u == v)
  have members (u : Fin n) : u ∈ selected ↔ u = v := by
    simp [selected]
  have small : selected ⊆ [v] := by
    intro u mem
    simp [(members u).mp mem]
  have full : [v] ⊆ selected := by
    intro u mem
    exact (members u).mpr (by simpa using mem)
  have unique : selected.Nodup :=
    (List.nodup_finRange n).sublist (List.filter_sublist ..)
  have bound := unique.length_le_of_subset small
  have atLeast := (show [v].Nodup by simp).length_le_of_subset full
  exact Nat.le_antisymm bound atLeast

theorem attached_count (g : FixedCyclePaths.Instance) (a : Fin g.graph.n → Fin g.graph.n → Bool) :
    (arcs (FixedPathCycle.attached g a).adjacent).length = (arcs a).length+2 := by
  change (arcs (FreshLastCycle.adjacent a (FixedPathCycle.outgoing g) (FixedPathCycle.incoming g))).length = _
  rw [label_invariant (FixedPathArcMask.positive g), PathCycleSemantics.masked_arcs]
  change (arcs a).length + PathCycleSemantics.maskSize (fun u => u == g.start) +
    PathCycleSemantics.maskSize (fun u => u == g.finish) = _
  rw [singleton_size,singleton_size]

end NPFormal.FixedPathArcCounts
