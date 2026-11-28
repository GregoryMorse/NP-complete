import NPFormal.CSP.SequentialSlots
import NPFormal.GraphMap.TypedSpine
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BlockRanks
open TypedSpine

def finSum (m n : Nat) : WitnessEquiv (Sum (Fin m) (Fin n)) (Fin (m+n)) where
  encode := Sum.elim (Fin.castAdd n) (Fin.natAdd m)
  decode := Fin.addCases Sum.inl Sum.inr
  decode_encode x := by cases x <;> simp
  encode_decode x := by
    refine Fin.addCases (motive:=fun x => Sum.elim (Fin.castAdd n) (Fin.natAdd m)
      (Fin.addCases (motive:=fun _ => Sum (Fin m) (Fin n)) Sum.inl Sum.inr x)=x) ?_ ?_ x <;> simp

def extendRight {A B C : Type} (e : WitnessEquiv B C) : WitnessEquiv (Sum A B) (Sum A C) where
  encode := Sum.elim Sum.inl (Sum.inr ∘ e.encode)
  decode := Sum.elim Sum.inl (Sum.inr ∘ e.decode)
  decode_encode x := by cases x <;> simp [e.decode_encode]
  encode_decode x := by cases x <;> simp [e.encode_decode]

def split {n : Nat} (d : Fin (n+1) → Nat) :
    WitnessEquiv (Σ i : Fin (n+1), Fin (d i)) (Sum (Fin (d 0)) (Σ i : Fin n, Fin (d i.succ))) where
  encode p := Fin.cases (motive:=fun i => Fin (d i) → Sum (Fin (d 0)) (Σ j : Fin n,Fin (d j.succ)))
    Sum.inl (fun i j => Sum.inr ⟨i,j⟩) p.1 p.2
  decode := Sum.elim (fun j => ⟨0,j⟩) (fun p => ⟨p.1.succ,p.2⟩)
  decode_encode p := by
    obtain ⟨i,j⟩ := p
    cases i using Fin.cases <;> simp
  encode_decode p := by cases p <;> simp

def blocks : (n : Nat) → (d : Fin n → Nat) →
    WitnessEquiv (Σ i : Fin n, Fin (d i)) (Fin (SequentialSlots.size n d))
  | 0,_ => ⟨fun p => Fin.elim0 p.1,fun i => Fin.elim0 i,
      fun p => Fin.elim0 p.1,fun i => Fin.elim0 i⟩
  | n+1,d => (split d).trans
    ((extendRight (blocks n (fun i => d i.succ))).trans (finSum (d 0) _))

theorem block_id (n : Nat) (d : Fin n → Nat) (i : Fin n) (j : Fin (d i)) :
    (blocks n d).encode ⟨i,j⟩=SequentialSlots.index n d i j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases (motive:=fun i => ∀ j,(blocks (n+1) d).encode ⟨i,j⟩=
      SequentialSlots.index (n+1) d i j) ?_ ?_ i j
    · intro j
      rfl
    · intro i j
      change ((blocks n (fun i => d i.succ)).encode ⟨i,j⟩).natAdd (d 0)=
        (SequentialSlots.index n (fun i => d i.succ) i j).natAdd (d 0)
      rw [ih]

def locate : (n : Nat) → (d : Fin n → Nat) →
    Fin (SequentialSlots.size n d) → (Σ i : Fin n,Fin (d i))
  | 0,_,i => Fin.elim0 i
  | n+1,d,i =>
    if first : i.val < d 0 then ⟨0,⟨i.val,first⟩⟩
    else
      let offset : Fin (SequentialSlots.size n (fun j => d j.succ)) :=
        ⟨i.val-d 0,by
          have inside : i.val < d 0 + SequentialSlots.size n (fun j => d j.succ) := i.isLt
          omega⟩
      let slot := locate n (fun j => d j.succ) offset
      ⟨slot.1.succ,slot.2⟩

theorem locate_index (n : Nat) (d : Fin n → Nat) (i : Fin n) (j : Fin (d i)) :
    locate n d (SequentialSlots.index n d i j)=⟨i,j⟩ := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i j
    · intro t
      change locate (n+1) d (t.castAdd (SequentialSlots.size n (fun a => d a.succ)))=_
      simp only [locate,Fin.val_castAdd,dite_eq_left t.isLt]
    · intro t
      let slot := SequentialSlots.index n (fun a => d a.succ) k t
      change locate (n+1) d (slot.natAdd (d 0))=_
      have later : ¬(slot.natAdd (d 0)).val < d 0 := by
        change ¬d 0+slot.val<d 0
        omega
      simp only [locate,dite_eq_right later]
      have offset : (⟨(slot.natAdd (d 0)).val-d 0,by
          have h := slot.isLt
          change d 0 + slot.val - d 0 < _
          omega⟩ : Fin (SequentialSlots.size n (fun a => d a.succ)))=slot := by
        apply Fin.ext
        change d 0 + slot.val - d 0=slot.val
        omega
      rw [offset,ih]

theorem locate_eq (n : Nat) (d : Fin n → Nat) (i : Fin (SequentialSlots.size n d)) :
    locate n d i=(blocks n d).decode i := by
  let p := (blocks n d).decode i
  have same : SequentialSlots.index n d p.1 p.2=i := by
    rw [← block_id]
    exact (blocks n d).encode_decode i
  rw [← show p=(blocks n d).decode i from rfl,← same,locate_index]

def orderedBlocks (n : Nat) (d : Fin n → Nat) :
    WitnessEquiv (Σ i : Fin n,Fin (d i)) (Fin (SequentialSlots.size n d)) where
  encode p := SequentialSlots.index n d p.1 p.2
  decode := locate n d
  decode_encode p := locate_index n d p.1 p.2
  encode_decode i := by
    rw [locate_eq,← block_id]
    exact (blocks n d).encode_decode i

def slotSum (s : Nat) (d : Fin s → Nat) :
    WitnessEquiv (Slot s (fun i => Fin (d i))) (Sum (Fin (s+3)) (Σ i : Fin s,Fin (d i))) where
  encode
    | .anchor i => .inl i
    | .value i a => .inr ⟨i,a⟩
  decode
    | .inl i => .anchor i
    | .inr ⟨i,a⟩ => .value i a
  decode_encode x := by cases x <;> rfl
  encode_decode x := by cases x <;> rfl

def vertices (s : Nat) (d : Fin s → Nat) :
    WitnessEquiv (Slot s (fun i => Fin (d i))) (Fin (s+3+SequentialSlots.size s d)) :=
  (slotSum s d).trans ((extendRight (orderedBlocks s d)).trans (finSum (s+3) _))

theorem anchor_id (s : Nat) (d : Fin s → Nat) (i : Fin (s+3)) :
    (vertices s d).encode (.anchor i)=i.castAdd _ := rfl

theorem value_id (s : Nat) (d : Fin s → Nat) (i : Fin s) (a : Fin (d i)) :
    (vertices s d).encode (.value i a)=(SequentialSlots.index s d i a).natAdd (s+3) := rfl

end NPFormal.BlockRanks
