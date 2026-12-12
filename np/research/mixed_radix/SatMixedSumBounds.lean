import SatMixedSum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatMixedSumBounds
open PositionalDigits SatMixedSum
open SatSubsetSum (m Digit digitIndex)
open SatDigitWitnesses (width clause_width)

def widen (p : CNF) : Item p → SatSubsetSum.Item p
  | .inl v => .inl v
  | .inr ⟨j,b⟩ => .inr (j,Fin.castLE (MixedRadix.slack_mono (clause_width p j)) b)

theorem widen_injective (p : CNF) : Function.Injective (widen p) := by
  intro u v same
  cases u with
  | inl u =>
    cases v with
    | inl v => exact congrArg (fun a => (Sum.inl a : Item p)) (Sum.inl.inj same)
    | inr v => cases v; cases same
  | inr u =>
    cases v with
    | inl v => cases u; cases same
    | inr v =>
      obtain ⟨j,b⟩ := u
      obtain ⟨k,c⟩ := v
      have pairs := Sum.inr.inj same
      have row := congrArg Prod.fst pairs
      change j=k at row
      subst k
      have bits : b=c := Fin.ext (congrArg (fun x => x.2.val) pairs)
      subst c
      rfl

theorem occurrence_agrees (p : CNF) (j : Fin (m p)) (v : Item p) :
    occurrence p j v=SatSubsetSum.occurrence p j (widen p v) := by
  unfold occurrence SatSubsetSum.occurrence
  congr 1
  funext l
  have f : (Sum.inl (l.index,l.positive) : SatSubsetSum.Item p)=
      widen p (.inl (l.index,l.positive)) := rfl
  rw [f]
  simp only [widen_injective p |>.eq_iff]

theorem slack_agrees (p : CNF) (j : Fin (m p)) (v : Item p) :
    slackWeight p j v=SatSubsetSum.slackWeight p j (widen p v) := by
  cases v with
  | inl v => rfl
  | inr x => cases x; rfl

theorem choice_agrees (p : CNF) (i : Fin p.n) (v : Item p) :
    choiceWeight p i v=SatSubsetSum.choiceWeight p i (widen p v) := by
  unfold choiceWeight SatSubsetSum.choiceWeight
  have low : (Sum.inl (i,false) : SatSubsetSum.Item p)=widen p (.inl (i,false)) := rfl
  have high : (Sum.inl (i,true) : SatSubsetSum.Item p)=widen p (.inl (i,true)) := rfl
  rw [low,high]
  simp only [widen_injective p |>.eq_iff]

theorem digits_agree (p : CNF) (v : Item p) (j : Digit p) :
    digits p v j=SatSubsetSum.digits p (widen p v) j := by
  cases j with
  | inl j => simp only [digits,SatSubsetSum.digits,occurrence_agrees,slack_agrees]
  | inr i => exact choice_agrees p i v

theorem radix_le (p : CNF) (j : Digit p) : radix p j≤base (width p) := by
  cases j with
  | inl j => exact MixedRadix.radix_le_uniform (clause_width p j)
  | inr i => exact Nat.le_max_left _ _

theorem target_digit_le (p : CNF) (j : Digit p) :
    targetDigit p j≤SatSubsetSum.targetDigit p j := by
  cases j with
  | inl j => exact MixedRadix.cap_mono (clause_width p j)
  | inr i => exact Nat.le_refl _

theorem item_le (p : CNF) (v : Item p) :
    itemValue p v≤SatSubsetSum.itemValue p (widen p v) := by
  unfold itemValue SatSubsetSum.itemValue
  rw [← MixedRadix.uniform]
  exact MixedRadix.monotone _ _ _ _ (fun j => radix_le p _)
    (fun j => Nat.le_of_eq (digits_agree p v _))

theorem target_le (p : CNF) : target p≤SatSubsetSum.target p := by
  unfold target SatSubsetSum.target
  rw [← MixedRadix.uniform]
  exact MixedRadix.monotone _ _ _ _ (fun j => radix_le p _) (fun j => target_digit_le p _)

theorem size_le (p : CNF) : size p≤SatSubsetSum.size p := by
  rw [size_formula,SatSubsetSum.size]
  apply Nat.add_le_add_left
  change (p.clauses.map (fun row => slackBits row.length)).sum≤p.clauses.length*SatSubsetSum.q p
  have bound : ∀ row∈p.clauses, slackBits row.length≤SatSubsetSum.q p := by
    intro row present
    obtain ⟨j,h⟩ := List.mem_iff_get.mp present
    rw [← h]
    exact MixedRadix.slack_mono (clause_width p j)
  generalize p.clauses=rows at bound ⊢
  induction rows with
  | nil => simp
  | cons row rest ih =>
    simpa [List.length_cons,Nat.add_mul,Nat.add_comm] using Nat.add_le_add
      (bound row List.mem_cons_self) (ih (fun row mem => bound row (List.mem_cons_of_mem _ mem)))

theorem fields_le (p : CNF) :
    (output p).itemBits≤(SatSubsetSum.output p).itemBits ∧
      (output p).targetBits≤(SatSubsetSum.output p).targetBits := by
  let old := SatSubsetSum.output p
  apply SumFields.fields_minimum _ _ old.itemBits old.targetBits old.itemBitsPositive old.targetBitsPositive
  · intro j
    let v := (itemIndex p).decode j
    have fit := old.itemsFit ((SatSubsetSum.itemIndex p).encode (widen p v))
    change SatSubsetSum.itemValue p ((SatSubsetSum.itemIndex p).decode
      ((SatSubsetSum.itemIndex p).encode (widen p v)))<2^old.itemBits at fit
    rw [(SatSubsetSum.itemIndex p).decode_encode] at fit
    exact Nat.lt_of_le_of_lt (item_le p v) fit
  · exact Nat.lt_of_le_of_lt (target_le p) old.targetFits

theorem payload_le (p : CNF) : SumFields.payload (output p)≤SumFields.payload (SatSubsetSum.output p) :=
  Nat.add_le_add (Nat.mul_le_mul (size_le p) (fields_le p).1) (fields_le p).2

theorem all_true_bits (n : Nat) : BitCodes.encode n (fun _ => true)=2^n-1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [BitCodes.encode,ite_true,ih,Nat.pow_succ]
    have positive := Nat.two_pow_pos n
    omega

theorem all_selected_clause (p : CNF) (j : Fin (m p)) :
    digitTotal p (fun _ => true) (.inl j)=widthAt p j+(cap (widthAt p j)-1) := by
  rw [clause_digit]
  simp [SatDigitWitnesses.selectedCount,readLayout,all_true_bits,cap,slackAt,widthAt]

theorem clause_radix_minimum (p : CNF) (j : Fin (m p)) (b : Nat)
    (targetBound : targetDigit p (.inl j)<b)
    (noCarry : ∀ w,digitTotal p w (.inl j)<b) : radix p (.inl j)≤b := by
  apply MixedRadix.clause_minimum _ _ targetBound
  rw [← all_selected_clause p j]
  exact noCarry _

theorem variable_radix_minimum (p : CNF) (i : Fin p.n) (b : Nat)
    (noCarry : ∀ w,digitTotal p w (.inr i)<b) : radix p (.inr i)≤b := by
  have h := noCarry (fun _ => true)
  rw [choice_digit] at h
  change 2<b at h
  exact h

end NPFormal.SatMixedSumBounds
