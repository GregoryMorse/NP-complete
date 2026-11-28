import NPFormal.PrivateLayout
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SequentialSlots

/-- Allocate the declared blocks from left to right, with no slot for a
    zero-sized block. This is the order used by ordinary table encoders. -/
def size : (n : Nat) → (Fin n → Nat) → Nat
  | 0,_ => 0
  | n+1,d => d 0 + size n (fun i => d i.succ)

def split {n : Nat} (Y : Fin (n+1) → Type) :
    WitnessEquiv (Y 0 × (∀ i : Fin n,Y i.succ)) (∀ i,Y i) where
  encode w := Fin.cases w.1 w.2
  decode w := (w 0,fun i => w i.succ)
  decode_encode w := by apply Prod.ext <;> simp
  encode_decode w := by funext i; refine Fin.cases ?_ (fun j => ?_) i <;> simp

def assignments (A : Type) : (n : Nat) → (d : Fin n → Nat) →
    WitnessEquiv ((i : Fin n) → Fin (d i) → A) (Fin (size n d) → A)
  | 0,_ => ⟨fun _ => fun i => Fin.elim0 i,fun _ => fun i => Fin.elim0 i,
    fun a => by funext i; exact Fin.elim0 i,fun a => by funext i; exact Fin.elim0 i⟩
  | n+1,d => (split (fun i => Fin (d i) → A)).symm.trans
    (((WitnessEquiv.refl _).product (assignments A n (fun i => d i.succ))).trans
      (PrivateLayout.join (d 0) (size n (fun i => d i.succ)) A))

def index : (n : Nat) → (d : Fin n → Nat) → (i : Fin n) → Fin (d i) → Fin (size n d)
  | 0,_ => fun i => Fin.elim0 i
  | n+1,d => Fin.cases
    (motive:=fun i => Fin (d i) → Fin (size (n+1) d))
    (fun j => j.castAdd (size n (fun i => d i.succ)))
    (fun i j => (index n (fun i => d i.succ) i j).natAdd (d 0))

theorem read_encode (A : Type) (n : Nat) (d : Fin n → Nat)
    (w : (i : Fin n) → Fin (d i) → A) (i : Fin n) (j : Fin (d i)) :
    (assignments A n d).encode w (index n d i j)=w i j := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i j
    · intro t
      change (PrivateLayout.join (d 0) (size n (fun i => d i.succ)) A).encode
        (w 0,(assignments A n (fun i => d i.succ)).encode (fun i => w i.succ))
        (t.castAdd _) = w 0 t
      exact Fin.addCases_left (motive:=fun _ => A) t
    · intro t
      let pos := index n (fun i => d i.succ) k t
      let prior := (assignments A n (fun i => d i.succ)).encode (fun i => w i.succ)
      change (PrivateLayout.join (d 0) (size n (fun i => d i.succ)) A).encode
        (w 0,prior) (pos.natAdd (d 0)) = w k.succ t
      exact (Fin.addCases_right (motive:=fun _ => A) pos).trans
        (ih (fun i => d i.succ) (fun i => w i.succ) k t)

theorem read_decode (A : Type) (n : Nat) (d : Fin n → Nat) (w : Fin (size n d) → A)
    (i : Fin n) (j : Fin (d i)) : (assignments A n d).decode w i j=w (index n d i j) := by
  have seen := read_encode A n d ((assignments A n d).decode w) i j
  rw [(assignments A n d).encode_decode] at seen
  exact seen.symm

theorem size_eq_sum (n : Nat) (d : Fin n → Nat) :
    size n d=((List.finRange n).map d).sum := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [size,List.finRange_succ,List.map_cons,List.map_map,List.sum_cons,
      Function.comp_def,ih]

theorem index_eq_offset (n : Nat) (d : Fin n → Nat) (i : Fin n) (j : Fin (d i)) :
    (index n d i j).val=(((List.finRange n).take i.val).map d).sum+j.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    refine Fin.cases ?_ (fun k => ?_) i j
    · intro t
      change t.val=(List.map d ((List.finRange (n+1)).take 0)).sum+t.val
      simp
    · intro t
      change d 0+(index n (fun i => d i.succ) k t).val=
        ((List.finRange (n+1)).take (k.val+1) |>.map d).sum+t.val
      simp only [List.finRange_succ,List.take_succ_cons,← List.map_take,List.map_cons,List.map_map,
        List.sum_cons,Function.comp_def]
      rw [ih (fun i => d i.succ) k t,Nat.add_assoc]

end NPFormal.SequentialSlots
