import PortGraphSlots
import GuardedUniqueness
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraph
open GuardedClauses GuardedUniqueness

def slotsForRow {r : Nat} (width : Fin r → Nat) (j : Fin r) : List (Position r width) :=
  (List.finRange (width j)).map (fun i => ⟨j,i⟩)

theorem slot_row {r : Nat} {width : Fin r → Nat} {j : Fin r} {p : Position r width}
    (mem : p ∈ slotsForRow width j) : p.1=j := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  rfl

private theorem row_slots_nodup {r : Nat} (width : Fin r → Nat) (j : Fin r) : (slotsForRow width j).Nodup := by
  unfold slotsForRow
  exact (List.nodup_finRange _).map _ (fun _ _ different same => different (eq_of_heq (Sigma.mk.inj same).2))

theorem slots_nodup {r : Nat} (width : Fin r → Nat) (rows : List (Fin r)) (h : rows.Nodup) :
    (rows.flatMap (slotsForRow width)).Nodup := by
  induction rows with
  | nil => exact List.nodup_nil
  | cons j rest ih =>
    have unique := List.nodup_cons.mp h
    change (slotsForRow width j ++ rest.flatMap (slotsForRow width)).Pairwise (· ≠ ·)
    rw [List.pairwise_append]
    refine ⟨row_slots_nodup width j,ih unique.2,?_⟩
    intro p here q there same
    subst q
    obtain ⟨k,belongs,member⟩ := List.mem_flatMap.mp there
    exact unique.1 ((slot_row here).symm.trans (slot_row member) ▸ belongs)

def owned {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (c : Fin m) : List (Position r width) :=
  ((List.finRange r).flatMap (slotsForRow width)).filter (fun p => t.owner p.1 p.2 == c)

theorem mem_owned {r m : Nat} {width : Fin r → Nat} (t : Tape width m)
    (c : Fin m) (p : Position r width) : p ∈ owned t c ↔ t.owner p.1 p.2=c := by
  have listed : p ∈ (List.finRange r).flatMap (slotsForRow width) :=
    List.mem_flatMap.mpr ⟨p.1,List.mem_finRange _,List.mem_map.mpr ⟨p.2,List.mem_finRange _,by cases p; rfl⟩⟩
  simp [owned,listed]

theorem owned_nodup {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (c : Fin m) : (owned t c).Nodup :=
  (slots_nodup width _ (List.nodup_finRange r)).filter _

def fromPosition {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (p : Position r width) : Vertex width m :=
  .row p.1 (entry (t.positive p.1) p.2)

theorem fromPosition_injective {r m : Nat} {width : Fin r → Nat} (t : Tape width m)
    {p q : Position r width} (same : fromPosition t p=fromPosition t q) : p=q := by
  rcases p with ⟨j,i⟩
  rcases q with ⟨k,a⟩
  have parts := Vertex.row.inj same
  cases parts.1
  exact congrArg (Sigma.mk j) (entry_injective (t.positive j) (eq_of_heq parts.2))

theorem slot_entry {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (p : Position r width) :
    Row.entry (row t p.1) p.2=fromPosition t p := by
  cases pos : t.positive p.1 p.2 <;> simp [Row.entry,row,fromPosition,entry,pos]

def clauseLayout {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) :
    Layout (Arc t mandatory) r m width where
  rows := rowLayout t mandatory
  clause := .clause
  arity c := (owned t c).length
  atSlot c := (owned t c).get
  belongs c q := congrArg Vertex.clause ((mem_owned ..).mp (List.get_mem ..))
  isolated j i := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro h <;> cases h
  uniqueEntry c i j same := by
    change Row.entry (row t _ ) _=Row.entry (row t _) _ at same
    simp only [slot_entry] at same
    have occupied := fromPosition_injective t same
    exact Fin.ext ((owned_nodup t c).getElem_inj.mp occupied)
  incoming c v h := by
    cases v with
    | spine j => exact h.elim
    | clause j => exact h.elim
    | row j a =>
      obtain ⟨i,eq,cid⟩ := h
      obtain ⟨k,fit,slot⟩ := List.mem_iff_getElem.mp ((mem_owned t c ⟨j,i⟩).mpr cid)
      refine ⟨⟨k,fit⟩,?_⟩
      change Row.entry (row t ((owned t c)[k]'fit).1) ((owned t c)[k]'fit).2=_
      rw [slot]
      exact (slot_entry t ⟨j,i⟩).trans (congrArg (Vertex.row j) eq.symm)

theorem partition_row {d : Nat} (x : Fin (rowSize d)) :
    x=right d ∨ (∃ i : Fin (d+1),x=guard i) ∨ ∃ i : Fin d,x=portA i ∨ x=portB i := by
  by_cases atEnd : x=right d
  · exact Or.inl atEnd
  · have fit := x.isLt
    have top : x.val≤3*d := by
      unfold rowSize at fit
      have different : x.val≠3*d+1 := fun same => atEnd (Fin.ext same)
      omega
    by_cases rem0 : x.val%3=0
    · let q : Fin (d+1) := ⟨x.val/3,by omega⟩
      exact Or.inr (Or.inl ⟨q,Fin.ext (by change x.val=3*(x.val/3); omega)⟩)
    · let q : Fin d := ⟨x.val/3,by omega⟩
      by_cases rem1 : x.val%3=1
      · exact Or.inr (Or.inr ⟨q,Or.inl (Fin.ext (by change x.val=3*(x.val/3)+1; omega))⟩)
      · exact Or.inr (Or.inr ⟨q,Or.inr (Fin.ext (by change x.val=3*(x.val/3)+2; omega))⟩)

theorem coverage {r m : Nat} {width : Fin r → Nat} (t : Tape width m) (mandatory : Bool) :
    Coverage (clauseLayout t mandatory) := by
  intro v
  cases v with
  | spine k =>
    by_cases h : k.val<r
    · exact Or.inl ⟨⟨k.val,h⟩,Or.inl (congrArg Vertex.spine (Fin.ext rfl))⟩
    · refine Or.inr (Or.inr ⟨.spine 0,?_⟩)
      intro u edge
      cases u with
      | spine j => exact congrArg Vertex.spine edge.2
      | clause j => exact edge.elim
      | row j x =>
        have index := congrArg Fin.val edge.1
        have within := j.isLt
        simp only [Fin.val_castSucc] at index
        omega
  | row j x =>
    refine Or.inl ⟨j,Or.inr ?_⟩
    rcases partition_row x with right|⟨i,guard⟩|⟨i,a|b⟩
    · exact Or.inl (congrArg (Vertex.row j) right)
    · exact Or.inr (Or.inl ⟨i,congrArg (Vertex.row j) guard⟩)
    · exact Or.inr (Or.inr ⟨i,Or.inl (congrArg (Vertex.row j) a)⟩)
    · exact Or.inr (Or.inr ⟨i,Or.inr (congrArg (Vertex.row j) b)⟩)
  | clause c => exact Or.inr (Or.inl ⟨c,rfl⟩)

end NPFormal.PortGraph
