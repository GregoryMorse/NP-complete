import NPFormal.Numeric.AnchorCore
import NPFormal.Numeric.BooleanBranches
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MarkerFrame
open PartitionCore

def items {n : Nat} (a : Fin n → Nat) (first second : Nat) : Fin (n+2) → Nat :=
  Fin.cases first (Fin.cases second a)

def encode {n : Nat} (w : Fin n → Bool) : Fin (n+2) → Bool := Fin.cases false (Fin.cases true w)

def decode {n : Nat} (w : Fin (n+2) → Bool) : Fin n → Bool := fun i => w i.succ.succ

theorem positive_items {n : Nat} (a : Fin n → Nat) (first second : Nat)
    (firstPositive : 0<first) (secondPositive : 0<second) (weights : ∀ i,0<a i) :
    ∀ i,0<items a first second i := by
  intro i
  refine Fin.cases firstPositive (fun j => ?_) i
  exact Fin.cases secondPositive weights j

theorem data_vector {n : Nat} (a : Fin n → Nat) (first second : Nat) :
    ((List.finRange (n+2)).map (items a first second))=
      first::second::((List.finRange n).map a) := by
  simp only [items,List.finRange_succ,List.map_cons,List.map_map,
    Function.comp_def,Fin.cases_zero,Fin.cases_succ]

theorem mass_items {n : Nat} (a : Fin n → Nat) (first second : Nat) :
    mass (items a first second)=first+second+mass a := by
  unfold MarkerFrame.items
  rw [AnchorCore.mass_cons,AnchorCore.mass_cons]
  omega

theorem weight_items {n : Nat} (a : Fin n → Nat) (first second : Nat) (w : Fin (n+2) → Bool) :
    weight (items a first second) w=(if w 0 then first else 0)+
      ((if w (Fin.succ 0) then second else 0)+weight a (decode w)) := by
  unfold MarkerFrame.items
  rw [AnchorCore.weight_cons_data]
  change (if w 0 then first else 0)+weight (Fin.cases second a) (fun i => w i.succ)=_
  rw [AnchorCore.weight_cons_data]
  rfl

theorem forced_second {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal))
    (gap : ∀ w,weight a w≠second+goal) (w : Model (items a first second)) :
    w.val (Fin.succ 0)=true := by
  have good := (truth_iff _ _).mp w.property
  have equation := good.2
  rw [mass_items,weight_items,good.1] at equation
  simp only [Bool.false_eq_true,ite_false,Nat.zero_add] at equation
  cases value : w.val (Fin.succ 0)
  · simp only [value,Bool.false_eq_true,ite_false,Nat.zero_add] at equation
    exact False.elim (gap (decode w.val) (by omega))
  · rfl

theorem encode_valid {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal)) (w : Fin n → Bool) (good : weight a w=goal) :
    truth (items a first second) (encode w)=true := by
  apply (truth_iff _ _).mpr
  refine ⟨rfl,?_⟩
  rw [weight_items,mass_items]
  simp only [MarkerFrame.encode,Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add]
  change 2*(second+weight a w)=first+second+mass a
  omega

theorem decode_valid {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal))
    (gap : ∀ w,weight a w≠second+goal) (w : Model (items a first second)) :
    weight a (decode w.val)=goal := by
  have good := (truth_iff _ _).mp w.property
  have secondTrue := forced_second a goal first second balance gap w
  have equation := good.2
  rw [weight_items,mass_items,good.1,secondTrue] at equation
  simp only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] at equation
  omega

theorem decode_encode {n : Nat} (w : Fin n → Bool) : decode (encode w)=w := by
  funext i
  rfl

theorem encode_decode {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal))
    (gap : ∀ w,weight a w≠second+goal) (w : Model (items a first second)) :
    encode (decode w.val)=w.val := by
  have firstFalse := ((truth_iff _ _).mp w.property).1
  have secondTrue := forced_second a goal first second balance gap w
  funext i
  refine Fin.cases firstFalse.symm (fun j => ?_) i
  exact Fin.cases secondTrue.symm (fun _ => rfl) j

def witnesses {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal)) (gap : ∀ w,weight a w≠second+goal) :
    WitnessEquiv {w : Fin n → Bool // weight a w=goal} (Model (items a first second)) where
  encode w := ⟨encode w.val,encode_valid a goal first second balance w.val w.property⟩
  decode w := ⟨decode w.val,decode_valid a goal first second balance gap w⟩
  decode_encode w := Subtype.ext (decode_encode w.val)
  encode_decode w := Subtype.ext (encode_decode a goal first second balance gap w)

theorem half_total {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal)) : mass (items a first second)/2=second+goal := by
  rw [mass_items]
  omega

theorem tail_false {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal)) (w : Fin n → Bool) :
    tailTruth (items a first second) (Fin.cases false w)=decide (weight a w=second+goal) := by
  unfold tailTruth
  rw [half_total a goal first second balance]
  change decide (weight (Fin.cases second a) (Fin.cases false w)=second+goal)=_
  rw [PartitionCore.weight_cons]
  simp only [Fin.cases_succ,Bool.false_eq_true,ite_false,Nat.zero_add]

theorem tail_true {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal)) (w : Fin n → Bool) :
    tailTruth (items a first second) (Fin.cases true w)=decide (weight a w=goal) := by
  unfold tailTruth
  rw [half_total a goal first second balance]
  change decide (weight (Fin.cases second a) (Fin.cases true w)=second+goal)=_
  rw [PartitionCore.weight_cons]
  simp only [Fin.cases_zero,Fin.cases_succ,ite_true]
  change decide (second+weight a w=second+goal)=_
  simp only [Nat.add_left_cancel_iff]

theorem count_law {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal)) :
    CountCubes.count (truth (items a first second))=
      CountCubes.count (fun w => decide (weight a w=goal))+
      CountCubes.count (fun w => decide (weight a w=second+goal)) := by
  have even : mass (items a first second)%2=0 := by rw [mass_items];omega
  rw [← PartitionCore.tail_count (items a first second) even,BooleanBranches.count_head]
  have falsePred : (fun w => tailTruth (items a first second) (Fin.cases false w))=
      (fun w => decide (weight a w=second+goal)) := funext (tail_false a goal first second balance)
  have truePred : (fun w => tailTruth (items a first second) (Fin.cases true w))=
      (fun w => decide (weight a w=goal)) := funext (tail_true a goal first second balance)
  rw [falsePred,truePred,Nat.add_comm]

theorem exact_count_iff_gap {n : Nat} (a : Fin n → Nat) (goal first second : Nat)
    (balance : first+second+mass a=2*(second+goal)) :
    CountCubes.count (truth (items a first second))=CountCubes.count (fun w => decide (weight a w=goal)) ↔
      ∀ w,weight a w≠second+goal := by
  rw [count_law a goal first second balance]
  have zero : CountCubes.count (fun w => decide (weight a w=second+goal))=0 ↔
      ∀ w,weight a w≠second+goal := by
    rw [BooleanBranches.count_zero_iff]
    constructor
    · intro rejects w good
      exact rejects w (decide_eq_true good)
    · intro gap w good
      exact gap w (of_decide_eq_true good)
  constructor
  · intro same
    apply zero.mp
    omega
  · intro gap
    have := zero.mpr gap
    omega

end NPFormal.MarkerFrame
