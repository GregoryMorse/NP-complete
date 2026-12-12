import MemoThresholdRank
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CoreThresholdRank
open BitThresholdRank (tail card_head sumEquiv)
open VertexSubsets (card)

def core {s t : Nat} (w : Fin (s+t) → Bool) : Fin s → Bool := fun i => w (i.castAdd t)

abbrev Words (s t k : Nat) (accept : (Fin s → Bool) → Bool) :=
  {w : Fin (s+t) → Bool // accept (core w)=true ∧ k≤card w}

def size : (s t k : Nat) → ((Fin s → Bool) → Bool) → Nat
  | 0,t,k,accept => if accept Fin.elim0 then MemoThresholdRank.fast t k else 0
  | s+1,t,k,accept =>
    size s t k (fun w => accept (Fin.cases false w)) +
    size s t (k-1) (fun w => accept (Fin.cases true w))

theorem card_cast {n m : Nat} (h : n=m) (w : Fin m → Bool) :
    card (fun i => w (Fin.cast h i))=card w := by subst m; rfl

def next {s t k : Nat} (accept : (Fin (s+1) → Bool) → Bool) :
    WitnessEquiv (Words (s+1) t k accept)
      (Sum (Words s t k (fun w => accept (Fin.cases false w)))
        (Words s t (k-1) (fun w => accept (Fin.cases true w)))) := by
  have dims : s+1+t=(s+t)+1 := by omega
  let e : WitnessEquiv (Fin (s+1+t) → Bool) (Fin (s+t+1) → Bool) := {
    encode w i := w (i.cast dims.symm)
    decode w i := w (i.cast dims)
    decode_encode _ := rfl
    encode_decode _ := rfl }
  let split := e.trans (BooleanBranches.prepend (s+t)).symm
  have unfolded (w : Bool × (Fin (s+t) → Bool)) :
      core (split.decode w)=Fin.cases w.1 (core w.2) ∧ card (split.decode w)=w.1.toNat+card w.2 := by
    change core (fun i => Fin.cases w.1 w.2 (Fin.cast dims i))=_ ∧
      card (fun i => Fin.cases w.1 w.2 (Fin.cast dims i))=_
    constructor
    · funext i
      refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
    · rw [card_cast]
      exact card_head w.1 w.2
  let branch (w : Bool × (Fin (s+t) → Bool)) :=
    accept (Fin.cases w.1 (core w.2))=true ∧ (k-w.1.toNat)≤card w.2
  have valid (w : Bool × (Fin (s+t) → Bool)) :
      branch w ↔ accept (core (split.decode w))=true ∧ k≤card (split.decode w) := by
    change (accept (Fin.cases w.1 (core w.2))=true ∧ k-w.1.toNat≤card w.2) ↔ _
    rw [(unfolded w).1,(unfolded w).2]
    apply and_congr_right'
    omega
  exact ((split.symm.restrict _ _ valid).symm).trans {
    encode w := if h : w.val.1 then .inr ⟨w.val.2,by simpa [branch,h] using w.property⟩
      else .inl ⟨w.val.2,by simpa [branch,h] using w.property⟩
    decode w := match w with
      | .inl a => ⟨(false,a.val),a.property⟩
      | .inr a => ⟨(true,a.val),a.property⟩
    decode_encode w := by rcases w with ⟨⟨b,w⟩,ok⟩; cases b <;> rfl
    encode_decode w := by cases w <;> rfl }

def baseCode (t k : Nat) (accept : (Fin 0 → Bool) → Bool) :
    WitnessEquiv (Words 0 t k accept) (Fin (size 0 t k accept)) := by
  have dims := Nat.zero_add t
  let e : WitnessEquiv (Fin (0+t) → Bool) (Fin t → Bool) := {
    encode w i := w (i.cast dims.symm)
    decode w i := w (i.cast dims)
    decode_encode _ := rfl
    encode_decode _ := rfl }
  have empty (w : Fin (0+t) → Bool) : core (s:=0) (t:=t) w=Fin.elim0 :=
    funext (fun i => Fin.elim0 i)
  by_cases h : accept Fin.elim0=true
  · rw [size,ite_eq_left h]
    exact (e.restrict _ _ (fun w => by
      change (accept (core w)=true ∧ k≤card w) ↔ k≤card (fun i => w (i.cast dims.symm))
      rw [card_cast]
      simp [empty w,h])).trans (MemoThresholdRank.rank t k)
  · rw [size,ite_eq_right h]
    exact ⟨fun w => (h (by simpa [empty w.val] using w.property.1)).elim,
      Fin.elim0,fun w => (h (by simpa [empty w.val] using w.property.1)).elim,fun i => Fin.elim0 i⟩

def rank : (s t k : Nat) → (accept : (Fin s → Bool) → Bool) →
    WitnessEquiv (Words s t k accept) (Fin (size s t k accept))
  | 0,t,k,accept => baseCode t k accept
  | s+1,t,k,accept => (next accept).trans
      ((sumEquiv (rank s t k _) (rank s t (k-1) _)).trans (BlockRanks.finSum _ _))

end NPFormal.CoreThresholdRank
