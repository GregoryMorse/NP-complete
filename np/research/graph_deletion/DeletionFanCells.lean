import DeletionFanInventory
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionFanCells
open TightCoverBudget DeletionFan DeletionPortSwitches
open DeletionPorts (origin)

abbrev Mark {n : Nat} {p : Fan n} (b : Islands p) := {i : Fin p.edges.length // b.marked i=true}

def satellite {n : Nat} {p : Fan n} {b : Islands p} (i : Mark b) : Satellite p :=
  ⟨i.val,⟨0,by rw [b.thin i.val i.property]; decide⟩⟩

def slot {n : Nat} {p : Fan n} {b : Islands p} (i : Mark b) (j : Fin 3) : Vertex p :=
  if j=0 then .inl (edge p i.val).1 else if j=1 then .inl (edge p i.val).2 else .inr (satellite i)

def label {n : Nat} {p : Fan n} (b : Islands p) : Vertex p → Option (Mark b × Fin 3)
  | .inl v => match locate b v with
      | none => none
      | some d => if h : b.marked d.1=true then some (⟨d.1,h⟩,if d.2 then 1 else 0) else none
  | .inr s => if h : b.marked s.1=true then some (⟨s.1,h⟩,2) else none

theorem three (j : Fin 3) : j=0 ∨ j=1 ∨ j=2 := by
  have small := j.isLt
  have vals : j.val=0 ∨ j.val=1 ∨ j.val=2 := by omega
  rcases vals with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

theorem label_core {n : Nat} {p : Fan n} {b : Islands p} (i : Mark b) (side : Bool) :
    label b (.inl (origin p (i.val,side)))=some (i,if side then 1 else 0) := by
  simp [label,locate_origin b (i.val,side) i.property,i.property]

theorem label_slot {n : Nat} {p : Fan n} {b : Islands p} (i : Mark b) (j : Fin 3) :
    label b (slot i j)=some (i,j) := by
  rcases three j with rfl | rfl | rfl
  · exact label_core i false
  · exact label_core i true
  · simp [slot,label,satellite,i.property]

theorem satellite_unique {n : Nat} {p : Fan n} {b : Islands p} (s : Satellite p)
    (marked : b.marked s.1=true) : s=satellite (b:=b) ⟨s.1,marked⟩ := by
  obtain ⟨i,j⟩ := s
  have thin : p.width i=1 := b.thin i marked
  have bound := j.isLt
  have zero : j.val=0 := by omega
  have code : j=⟨0,by omega⟩ := Fin.ext zero
  exact Sigma.ext rfl (heq_of_eq code)

theorem slot_label {n : Nat} {p : Fan n} {b : Islands p} (v : Vertex p) (i : Mark b) (j : Fin 3)
    (h : label b v=some (i,j)) : v=slot i j := by
  cases v with
  | inl v =>
    cases found : locate b v with
    | none => simp [label,found] at h
    | some d =>
      obtain ⟨yes,position⟩ := locate_facts b v d found
      have same : (⟨d.1,yes⟩,if d.2 then 1 else 0)=(i,j) := by simpa [label,found,yes] using h
      have sameIndex : (⟨d.1,yes⟩ : Mark b)=i := congrArg Prod.fst same
      have sameSlot : (if d.2 then 1 else 0 : Fin 3)=j := congrArg Prod.snd same
      rw [← sameIndex,← sameSlot]
      cases side : d.2 <;> simp [slot,← position,origin,side]
  | inr s =>
    by_cases marked : b.marked s.1=true
    · have same : (⟨s.1,marked⟩,2)=(i,j) := by simpa [label,marked] using h
      have sameIndex : (⟨s.1,marked⟩ : Mark b)=i := congrArg Prod.fst same
      have sameSlot : (2 : Fin 3)=j := congrArg Prod.snd same
      rw [← sameIndex,← sameSlot]
      change Sum.inr s=Sum.inr (satellite (b:=b) ⟨s.1,marked⟩)
      exact congrArg Sum.inr (satellite_unique (b:=b) s marked)
    · simp [label,marked] at h

def readCode (left right : Bool) : Fin 3 := if left then 0 else if right then 1 else 2

def read {n : Nat} {p : Fan n} {b : Islands p} (w : Vertex p → Bool) (i : Mark b) : Fin 3 :=
  readCode (w (slot i 0)) (w (slot i 1))

def replace {n : Nat} {p : Fan n} {b : Islands p} (w : Vertex p → Bool) (codes : Mark b → Fin 3)
    (v : Vertex p) : Bool :=
  match label b v with
  | none => w v
  | some (i,j) => decide (codes i=j)

def OnePer {n : Nat} {p : Fan n} (b : Islands p) (w : Vertex p → Bool) : Prop :=
  ∀ i : Mark b,∀ j,w (slot i j)=decide (read w i=j)

theorem local_code : ∀ x y z : Bool,
    x.toNat+y.toNat+z.toNat=1 → ∀ j : Fin 3,
      (if j=0 then x else if j=1 then y else z)=decide (readCode x y=j) := by decide

theorem from_local_counts {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (counts : ∀ i : Mark b,(w (slot i 0)).toNat+(w (slot i 1)).toNat+(w (slot i 2)).toNat=1) :
    OnePer b w := by
  intro i j
  have slotRead : w (slot i j)=(if j=0 then w (slot i 0) else if j=1 then w (slot i 1) else w (slot i 2)) := by
    rcases three j with rfl | rfl | rfl <;> rfl
  rw [slotRead]
  exact local_code _ _ _ (counts i) j

theorem from_inventory {n q : Nat} {p : Fan n} {b : Islands p} (c : DeletionPortProduct.Certificate p b q)
    {w : Vertex p → Bool} (inv : DeletionFanInventory.Inventory p w (n-q) b.marked) : OnePer b w := by
  apply from_local_counts
  intro i
  simpa [slot,satellite] using DeletionFanInventory.one_local_cut c inv i.val i.property

theorem replace_at {n : Nat} {p : Fan n} {b : Islands p} (w : Vertex p → Bool) (codes : Mark b → Fin 3)
    (i : Mark b) (j : Fin 3) : replace w codes (slot i j)=decide (codes i=j) := by
  simp [replace,label_slot]

theorem read_replace {n : Nat} {p : Fan n} {b : Islands p} (w : Vertex p → Bool) (codes : Mark b → Fin 3)
    (i : Mark b) : read (replace w codes) i=codes i := by
  have id : ∀ j : Fin 3,readCode (decide (j=0)) (decide (j=1))=j := by decide
  simpa [read,replace_at] using id (codes i)

theorem replaced_one {n : Nat} {p : Fan n} {b : Islands p} (w : Vertex p → Bool) (codes : Mark b → Fin 3) :
    OnePer b (replace w codes) := by
  intro i j
  rw [replace_at,read_replace]

theorem replace_read {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (valid : OnePer b w) : replace w (read w (b:=b))=w := by
  funext v
  cases state : label b v with
  | none => simp [replace,state]
  | some stateValue =>
    obtain ⟨i,j⟩ := stateValue
    rw [slot_label v i j state,replace_at,valid i j]

theorem replace_twice {n : Nat} {p : Fan n} {b : Islands p} (w : Vertex p → Bool) (a z : Mark b → Fin 3) :
    replace (replace w a) z=replace w z := by
  funext v
  cases state : label b v with
  | none => simp [replace,state]
  | some pos => simp [replace,state]

end NPFormal.DeletionFanCells
