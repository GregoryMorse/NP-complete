import PortGraph
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph
open GuardedClauses GuardedRows PortChain PortEndpoints PortTraversal

section Local

variable {d : Nat} (positive : Fin d → Bool)

theorem entry_bounds (i : Fin d) : 3*i.val+1≤(entry positive i).val ∧ (entry positive i).val≤3*i.val+2 := by
  cases p : positive i <;> simp only [entry,p,Bool.false_eq_true,ite_false,ite_true,portA,portB] <;> omega

theorem leave_bounds (i : Fin d) : 3*i.val+1≤(leave positive i).val ∧ (leave positive i).val≤3*i.val+2 := by
  cases p : positive i <;> simp only [leave,p,Bool.false_eq_true,ite_false,ite_true,portA,portB] <;> omega

theorem entry_ne_return (i k : Fin d) : entry positive i≠leave positive k := by
  intro same
  have val := congrArg Fin.val same
  have a := entry_bounds positive i
  have b := leave_bounds positive k
  have sameIndex : i=k := Fin.ext (by omega)
  subst k
  exact entry_ne_leave positive _ same

def IsEnd (x : Fin (rowSize d)) : Prop := x=left d ∨ x=right d

theorem not_end_of_port_range (i : Fin d) (x : Fin (rowSize d))
    (lo : 3*i.val+1≤x.val) (hi : x.val≤3*i.val+2) : ¬IsEnd x := by
  rintro (rfl|rfl)
  · simp only [left] at lo
    omega
  · have := i.isLt
    simp only [right] at hi
    omega

theorem guard_not_end (i : Fin d) : ¬IsEnd (guard i.succ) := by
  rintro (h|h) <;> have value := congrArg Fin.val h <;> simp only [guard,left,right,Fin.val_succ] at value <;> omega

theorem entry_ne_guard (i : Fin d) (k : Fin (d+1)) : entry positive i≠guard k := by
  intro same
  have val := congrArg Fin.val same
  simp only [guard] at val
  have := entry_bounds positive i
  omega

theorem leave_ne_guard (i : Fin d) (k : Fin (d+1)) : leave positive i≠guard k := by
  intro same
  have val := congrArg Fin.val same
  simp only [guard] at val
  have := leave_bounds positive i
  omega

theorem left_neighbor (x : Fin (rowSize d)) (h : adjacentOffsets (left d).val x.val) : x=firstInner d := by
  apply Fin.ext
  simp only [adjacentOffsets,left,firstInner] at *
  omega

theorem right_neighbor (x : Fin (rowSize d)) (h : adjacentOffsets (right d).val x.val) : x=lastInner d := by
  apply Fin.ext
  have fit := x.isLt
  simp only [adjacentOffsets,right,lastInner,guard,Fin.val_last,rowSize] at *
  omega

theorem guard_neighbor (i : Fin d) (x : Fin (rowSize d)) (h : adjacentOffsets (guard i.succ).val x.val) :
    x=portB i ∨ x=nextInner i := by
  simp only [adjacentOffsets,guard,Fin.val_succ] at h
  rcases h with next|prev
  · exact Or.inr (Fin.ext (by simp only [nextInner]; omega))
  · exact Or.inl (Fin.ext (by simp only [portB]; omega))

theorem a_neighbor (i : Fin d) (x : Fin (rowSize d)) (h : adjacentOffsets (portA i).val x.val) :
    x=guard i.castSucc ∨ x=portB i := by
  simp only [adjacentOffsets,portA] at h
  rcases h with next|prev
  · exact Or.inr (Fin.ext (by simp only [portB]; omega))
  · exact Or.inl (Fin.ext (by simp only [guard,Fin.val_castSucc]; omega))

theorem b_neighbor (i : Fin d) (x : Fin (rowSize d)) (h : adjacentOffsets (portB i).val x.val) :
    x=portA i ∨ x=guard i.succ := by
  simp only [adjacentOffsets,portB] at h
  rcases h with next|prev
  · exact Or.inr (Fin.ext (by simp only [guard,Fin.val_succ]; omega))
  · exact Or.inl (Fin.ext (by simp only [portA]; omega))

theorem offsets_symm {a b : Nat} (h : adjacentOffsets a b) : adjacentOffsets b a := h.symm

end Local

section Graph

variable {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool)

theorem into_row (j : Fin r) (x : Fin (rowSize (width j))) (u : Vertex width m) (h : Arc t mandatory u (.row j x)) :
    (IsEnd x ∧ u=.spine j.castSucc) ∨
    (∃ y, u=.row j y ∧ line mandatory (t.positive j) y.val x.val) ∨
    (∃ i, x=leave (t.positive j) i ∧ u=.clause (t.owner j i)) := by
  cases u with
  | spine k =>
    exact Or.inl ⟨h.2,congrArg Vertex.spine h.1⟩
  | row k y =>
    have same := h.1
    subst k
    exact Or.inr (Or.inl ⟨y,rfl,h.2⟩)
  | clause c =>
    obtain ⟨i,atPort,atClause⟩ := h
    exact Or.inr (Or.inr ⟨i,atPort,congrArg Vertex.clause atClause.symm⟩)

theorem out_of_row (j : Fin r) (x : Fin (rowSize (width j))) (u : Vertex width m) (h : Arc t mandatory (.row j x) u) :
    (IsEnd x ∧ u=.spine j.succ) ∨
    (∃ y,u=.row j y ∧ line mandatory (t.positive j) x.val y.val) ∨
    (∃ i,x=entry (t.positive j) i ∧ u=.clause (t.owner j i)) := by
  cases u with
  | spine k =>
    exact Or.inl ⟨h.2,congrArg Vertex.spine h.1⟩
  | row k y =>
    have same := h.1
    subst k
    exact Or.inr (Or.inl ⟨y,rfl,h.2⟩)
  | clause c =>
    obtain ⟨i,atPort,atClause⟩ := h
    exact Or.inr (Or.inr ⟨i,atPort,congrArg Vertex.clause atClause.symm⟩)

theorem spine_departure (j : Fin r) (u : Vertex width m) (h : Arc t mandatory (.spine j.castSucc) u) :
    u=.row j (left _) ∨ u=.row j (right _) := by
  cases u with
  | spine k =>
    have pos := congrArg Fin.val h.1
    simp only [Fin.val_castSucc,Fin.val_last] at pos
    have := j.isLt
    omega
  | row k y =>
    have same : j=k := Fin.ext (congrArg (fun x : Fin (r+1) => x.val) h.1)
    subst k
    exact h.2.imp (congrArg (Vertex.row j)) (congrArg (Vertex.row j))
  | clause c => exact h.elim

theorem spine_arrival (j : Fin r) (u : Vertex width m) (h : Arc t mandatory u (.spine j.succ)) :
    u=.row j (left _) ∨ u=.row j (right _) := by
  cases u with
  | spine k =>
    have pos := congrArg Fin.val h.2
    simp only [Fin.val_succ,Fin.val_zero] at pos
    omega
  | row k y =>
    have same : j=k := Fin.ext (by have q := congrArg Fin.val h.1; simp only [Fin.val_succ] at q; omega)
    subst k
    exact h.2.imp (congrArg (Vertex.row j)) (congrArg (Vertex.row j))
  | clause c => exact h.elim

theorem endpoint_limits (j : Fin r) (x inner : Fin (rowSize (width j)))
    (near : ∀ y,adjacentOffsets x.val y.val → y=inner)
    (noEntry : ∀ i,x≠entry (t.positive j) i)
    (noReturn : ∀ i,x≠leave (t.positive j) i) :
    (∀ u,Arc t mandatory u (.row j x) → u=.spine j.castSucc ∨ u=.row j inner) ∧
    (∀ u,Arc t mandatory (.row j x) u → u=.spine j.succ ∨ u=.row j inner) := by
  constructor
  · intro u h
    rcases into_row t mandatory j x u h with ⟨_,rfl⟩|⟨y,rfl,connected⟩|⟨i,atPort,_⟩
    · exact Or.inl rfl
    · exact Or.inr (congrArg _ (near y (offsets_symm connected.1)))
    · exact (noReturn i atPort).elim
  · intro u h
    rcases out_of_row t mandatory j x u h with ⟨_,rfl⟩|⟨y,rfl,connected⟩|⟨i,atPort,_⟩
    · exact Or.inl rfl
    · exact Or.inr (congrArg _ (near y connected.1))
    · exact (noEntry i atPort).elim

theorem ends (j : Fin r) : Ends (Arc t mandatory) (.spine j.castSucc) (.spine j.succ)
    (.row j (left _)) (.row j (right _)) (.row j (firstInner _)) (.row j (lastInner _)) := by
  have noLeftEntry (i : Fin (width j)) : left _≠entry (t.positive j) i := fun h =>
    not_end_of_port_range i _ (entry_bounds (t.positive j) i).1 (entry_bounds (t.positive j) i).2 (Or.inl h.symm)
  have noRightEntry (i : Fin (width j)) : right _≠entry (t.positive j) i := fun h =>
    not_end_of_port_range i _ (entry_bounds (t.positive j) i).1 (entry_bounds (t.positive j) i).2 (Or.inr h.symm)
  have noLeftReturn (i : Fin (width j)) : left _≠leave (t.positive j) i := fun h =>
    not_end_of_port_range i _ (leave_bounds (t.positive j) i).1 (leave_bounds (t.positive j) i).2 (Or.inl h.symm)
  have noRightReturn (i : Fin (width j)) : right _≠leave (t.positive j) i := fun h =>
    not_end_of_port_range i _ (leave_bounds (t.positive j) i).1 (leave_bounds (t.positive j) i).2 (Or.inr h.symm)
  have l := endpoint_limits t mandatory j (left _) _ left_neighbor noLeftEntry noLeftReturn
  have rr := endpoint_limits t mandatory j (right _) _ right_neighbor noRightEntry noRightReturn
  exact ⟨spine_departure t mandatory j,spine_arrival t mandatory j,l.1,l.2,rr.1,rr.2,
    fun same => by
      have index := congrArg Fin.val (eq_of_heq (Vertex.row.inj same).2)
      simp only [left,right] at index
      omega⟩

theorem guard_limits (j : Fin r) (i : Fin (width j)) :
    (∀ u,Arc t mandatory u (.row j (guard i.succ)) →
      u=.row j (portB i) ∨ u=.row j (nextInner i)) ∧
    (∀ u,Arc t mandatory (.row j (guard i.succ)) u →
      u=.row j (portB i) ∨ u=.row j (nextInner i)) := by
  constructor
  · intro u h
    rcases into_row t mandatory j (guard i.succ) u h with ⟨endHere,_⟩|⟨y,rfl,connected⟩|⟨k,atPort,_⟩
    · exact (guard_not_end i endHere).elim
    · exact (guard_neighbor i y (offsets_symm connected.1)).imp (congrArg _) (congrArg _)
    · exact (leave_ne_guard (t.positive j) k _ atPort.symm).elim
  · intro u h
    rcases out_of_row t mandatory j (guard i.succ) u h with ⟨endHere,_⟩|⟨y,rfl,connected⟩|⟨k,atPort,_⟩
    · exact (guard_not_end i endHere).elim
    · exact (guard_neighbor i y connected.1).imp (congrArg _) (congrArg _)
    · exact (entry_ne_guard (t.positive j) k _ atPort.symm).elim

end Graph

end NPFormal.PortGraph
