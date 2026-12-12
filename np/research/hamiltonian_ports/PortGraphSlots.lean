import PortGraphIncidence
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph
open GuardedClauses GuardedRows PortChain PortEndpoints PortTraversal

def entryGuard {d : Nat} (positive : Fin d → Bool) (i : Fin d) : Fin (rowSize d) :=
  if positive i then guard i.castSucc else guard i.succ

def leaveGuard {d : Nat} (positive : Fin d → Bool) (i : Fin d) : Fin (rowSize d) :=
  if positive i then guard i.succ else guard i.castSucc

theorem entry_neighbors {d : Nat} (positive : Fin d → Bool) (i : Fin d) (x : Fin (rowSize d))
    (h : adjacentOffsets (entry positive i).val x.val) : x=entryGuard positive i ∨ x=leave positive i := by
  cases p : positive i
  · have near := (b_neighbor i x (by simpa only [entry,p,Bool.false_eq_true,ite_false] using h)).symm
    simpa only [entryGuard,leave,p,Bool.false_eq_true,ite_false] using near
  · have near := a_neighbor i x (by simpa only [entry,p,ite_true] using h)
    simpa only [entryGuard,leave,p,ite_true] using near

theorem leave_neighbors {d : Nat} (positive : Fin d → Bool) (i : Fin d) (x : Fin (rowSize d))
    (h : adjacentOffsets (leave positive i).val x.val) : x=entry positive i ∨ x=leaveGuard positive i := by
  cases p : positive i
  · have near := (a_neighbor i x (by simpa only [leave,p,Bool.false_eq_true,ite_false] using h)).symm
    simpa only [leaveGuard,entry,p,Bool.false_eq_true,ite_false] using near
  · have near := b_neighbor i x (by simpa only [leave,p,ite_true] using h)
    simpa only [leaveGuard,entry,p,ite_true] using near

private theorem guardChoice {d : Nat} (positive : Fin d → Bool) (i : Fin d) :
    (∃ k,entryGuard positive i=guard k) ∧ (∃ k,leaveGuard positive i=guard k) := by
  cases h : positive i
  · exact ⟨⟨i.succ,by simp [entryGuard,h]⟩,⟨i.castSucc,by simp [leaveGuard,h]⟩⟩
  · exact ⟨⟨i.castSucc,by simp [entryGuard,h]⟩,⟨i.succ,by simp [leaveGuard,h]⟩⟩

theorem signed_slot {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool)
    (j : Fin r) (i : Fin (width j)) :
    Slot (Arc t mandatory) (.row j (entryGuard (t.positive j) i)) (.row j (entry (t.positive j) i))
      (.row j (leave (t.positive j) i)) (.row j (leaveGuard (t.positive j) i)) (.clause (t.owner j i)) := by
  let positive := t.positive j
  let a := entry positive i
  let b := leave positive i
  have aClear := not_end_of_port_range i a (entry_bounds positive i).1 (entry_bounds positive i).2
  have bClear := not_end_of_port_range i b (leave_bounds positive i).1 (leave_bounds positive i).2
  constructor
  · intro u h
    rcases into_row t mandatory j a u h with ⟨bad,_⟩|⟨y,rfl,connected⟩|⟨k,same,_⟩
    · exact (aClear bad).elim
    · exact (entry_neighbors positive i y (offsets_symm connected.1)).imp (congrArg _) (congrArg _)
    · exact (entry_ne_return positive i k same).elim
  · intro u h
    rcases out_of_row t mandatory j a u h with ⟨bad,_⟩|⟨y,rfl,connected⟩|⟨k,same,atClause⟩
    · exact (aClear bad).elim
    · exact (entry_neighbors positive i y connected.1).imp (congrArg _) (fun q => Or.inl (congrArg _ q))
    · have eq := entry_injective positive same
      exact Or.inr (Or.inr (eq.symm ▸ atClause))
  · intro u h
    rcases into_row t mandatory j b u h with ⟨bad,_⟩|⟨y,rfl,connected⟩|⟨k,same,atClause⟩
    · exact (bClear bad).elim
    · exact (leave_neighbors positive i y (offsets_symm connected.1)).imp (congrArg _)
        (fun q => Or.inl (congrArg _ q))
    · have eq := leave_injective positive same
      exact Or.inr (Or.inr (eq.symm ▸ atClause))
  · intro u h
    rcases out_of_row t mandatory j b u h with ⟨bad,_⟩|⟨y,rfl,connected⟩|⟨k,same,_⟩
    · exact (bClear bad).elim
    · exact (leave_neighbors positive i y connected.1).imp (congrArg _) (congrArg _)
    · exact (entry_ne_return positive k i same.symm).elim
  · intro same
    obtain ⟨k,h⟩ := (guardChoice positive i).1
    have same := eq_of_heq (Vertex.row.inj same).2
    exact leave_ne_guard positive i k (same.symm.trans h)
  · intro same
    obtain ⟨k,h⟩ := (guardChoice positive i).2
    have same := eq_of_heq (Vertex.row.inj same).2
    exact entry_ne_guard positive i k (same.symm.trans h)
  · intro same
    cases same

def rowLayout {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) (j : Fin r) :
    GuardedRows.Layout (Arc t mandatory) (width j) where
  row := row t j
  before := .spine j.castSucc
  after := .spine j.succ
  right := .row j (right _)
  endpoints := by rw [first_inner]; exact ends t mandatory j
  guardsIn i := by rw [next_inner]; exact (guard_limits t mandatory j i).1
  guardsOut i := by rw [next_inner]; exact (guard_limits t mandatory j i).2
  ports i := by
    have spec := signed_slot t mandatory j i
    change localSpec _ (t.positive j i) _ _ _ _ _
    cases p : t.positive j i <;>
      simpa only [localSpec,row,entry,leave,entryGuard,leaveGuard,p,Bool.false_eq_true,ite_false,ite_true] using spec

theorem mandatory_slot_missing {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (j : Fin r)
    (i : Fin (width j)) : omittedBypass (Arc t true) (t.positive j i)
      (.row j (portA i)) (.row j (portB i)) := by
  have missing : ¬Arc t true (.row j (entry (t.positive j) i)) (.row j (leave (t.positive j) i)) :=
    fun h => h.2.2 rfl ⟨i,rfl,rfl⟩
  cases p : t.positive j i <;>
    simpa only [omittedBypass,entry,leave,p,Bool.false_eq_true,ite_false,ite_true] using missing

end NPFormal.PortGraph
