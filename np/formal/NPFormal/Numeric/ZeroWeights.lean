import NPFormal.Numeric.ZeroLayout
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ZeroWeights
open PartitionCore ZeroLayout

theorem mass_expanded {n m : Nat} (p : Pattern n m) (base : Nat) :
    mass (expanded p base)=mass (source p)+2*tagMass p base := by
  induction p generalizing base with
  | empty => rfl
  | keep value positive tail ih =>
    change mass (Fin.cases value (expanded tail base))=mass (Fin.cases value (source tail))+2*tagMass tail base
    rw [AnchorCore.mass_cons,AnchorCore.mass_cons,ih]
    omega
  | zero tail ih =>
    change mass (Fin.cases base (Fin.cases base (expanded tail (2*base))))=
      mass (Fin.cases 0 (source tail))+2*(base+tagMass tail (2*base))
    rw [AnchorCore.mass_cons,AnchorCore.mass_cons,AnchorCore.mass_cons,ih]
    omega

theorem zeros_le {n m : Nat} (p : Pattern n m) : zeros p≤n := by
  induction p with
  | empty => exact Nat.le_refl _
  | keep value positive tail ih => change zeros tail≤_;omega
  | zero tail ih => change zeros tail+1≤_;omega

theorem encode_weight {n m : Nat} (p : Pattern n m) (base : Nat) (w : Fin n → Bool) :
    weight (expanded p base) (encode p w)=weight (source p) w+tagMass p base := by
  induction p generalizing base with
  | empty => rfl
  | keep value positive tail ih =>
    have tailWeight := ih base (fun i => w i.succ)
    simp only [expanded,source,encode,tagMass,PartitionCore.weight_cons,AnchorCore.weight_cons_data,
      Fin.cases_zero,Fin.cases_succ] at ⊢
    change (if w 0 then value else 0)+weight (expanded tail base) (encode tail (fun i => w i.succ))=
      (if w 0 then value else 0)+weight (source tail) (fun i => w i.succ)+tagMass tail base
    omega
  | zero tail ih =>
    have tailWeight := ih (2*base) (fun i => w i.succ)
    cases flag : w 0 <;>
      simp only [expanded,source,encode,tagMass,PartitionCore.weight_cons,AnchorCore.weight_cons_data,
        Fin.cases_zero,Fin.cases_succ,flag,Bool.not_false,Bool.not_true,Bool.false_eq_true,
        ite_false,ite_true,Nat.zero_add,Nat.add_zero] at ⊢ <;> rw [tailWeight] <;> omega

theorem decomposition {n m : Nat} (p : Pattern n m) (base : Nat) (w : Fin m → Bool) :
    (weight (expanded p base) w : Int)=(weight (source p) (decode p w) : Int)+
      (tagMass p base : Int)+PartitionTags.signedSum (terms p base w) := by
  induction p generalizing base with
  | empty => rfl
  | keep value positive tail ih =>
    have tailEquation := ih base (fun i => w i.succ)
    have sourceEta : weight (fun i => source tail i) (decode tail (fun i => w i.succ))=
      weight (source tail) (decode tail (fun i => w i.succ)) := rfl
    cases flag : w 0 <;>
      simp only [expanded,source,decode,tagMass,terms,PartitionCore.weight_cons,AnchorCore.weight_cons_data,
        Fin.cases_zero,Fin.cases_succ,flag,Bool.false_eq_true,ite_false,ite_true,
        Nat.zero_add,Int.natCast_add] at ⊢ <;> omega
  | zero tail ih =>
    have tailEquation := ih (2*base) (fun i => w i.succ.succ)
    have sourceEta : weight (fun i => source tail i) (decode tail (fun i => w i.succ.succ))=
      weight (source tail) (decode tail (fun i => w i.succ.succ)) := rfl
    simp only [PartitionTags.signedSum] at tailEquation
    cases first : w 0 <;> cases second : w (Fin.succ 0) <;>
      simp only [expanded,source,decode,tagMass,terms,PartitionCore.weight_cons,AnchorCore.weight_cons_data,
        Fin.cases_zero,Fin.cases_succ,first,second,Bool.false_eq_true,ite_false,ite_true,
        Nat.zero_add,Nat.add_zero,Int.natCast_add,PartitionTags.signedSum,List.map_cons,List.sum_cons,
        digit,IntegerSums.bit,Int.sub_zero,Int.add_zero,Int.zero_add,Int.mul_neg_one,Int.mul_zero,Int.mul_one] at ⊢ <;> omega

structure Description {n : Nat} (a : Fin n → Nat) where
  size : Nat
  pattern : Pattern n size
  original : source pattern=a

def describe : {n : Nat} → (a : Fin n → Nat) → Description a
  | 0,a => ⟨0,.empty,by funext i;exact Fin.elim0 i⟩
  | n+1,a =>
    let tail := describe (fun i : Fin n => a i.succ)
    if zero : a 0=0 then
      ⟨tail.size+2,.zero tail.pattern,by
        funext i
        refine Fin.cases zero.symm (fun j => ?_) i
        exact congrFun tail.original j⟩
    else
      ⟨tail.size+1,.keep (a 0) (Nat.pos_of_ne_zero zero) tail.pattern,by
        funext i
        refine Fin.cases rfl (fun j => ?_) i
        exact congrFun tail.original j⟩

theorem described_dimension {n : Nat} (a : Fin n → Nat) : (describe a).size=n+zeros (describe a).pattern :=
  dimension (describe a).pattern

end NPFormal.ZeroWeights
