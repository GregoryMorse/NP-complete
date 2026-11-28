import NPFormal.PartitionCore
import NPFormal.SumResolve
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.AnchorCore
open PartitionCore

def items {n : Nat} (a : Fin n → Nat) (target shift : Nat) : Fin (n+2) → Nat :=
  Fin.cases (mass a+shift-target) (Fin.cases (target+shift) a)

def encode {n : Nat} (w : Fin n → Bool) : Fin (n+2) → Bool :=
  Fin.cases false (Fin.cases true (complement w))

def decode {n : Nat} (w : Fin (n+2) → Bool) : Fin n → Bool :=
  complement (fun i => w i.succ.succ)

theorem mass_cons {n : Nat} (head : Nat) (a : Fin n → Nat) :
    mass (Fin.cases head a)=head+mass a := by
  simp [mass,List.finRange_succ,List.map_map,Function.comp_def]

theorem weight_cons_data {n : Nat} (head : Nat) (a : Fin n → Nat) (w : Fin (n+1) → Bool) :
    weight (Fin.cases head a) w=(if w 0 then head else 0)+weight a (fun i => w i.succ) := by
  simp [weight,LinearPairs.naturalValue,List.finRange_succ,List.map_map,Function.comp_def]

theorem selected_bound {n : Nat} (a : Fin n → Nat) (w : Fin n → Bool) : weight a w≤mass a := by
  have balance := complement_weight a w
  omega

theorem mass_items {n : Nat} (a : Fin n → Nat) (target shift : Nat) (feasible : target≤mass a) :
    mass (items a target shift)=2*(mass a+shift) := by
  unfold AnchorCore.items
  rw [AnchorCore.mass_cons,AnchorCore.mass_cons]
  omega

theorem weight_items {n : Nat} (a : Fin n → Nat) (target shift : Nat) (w : Fin (n+2) → Bool) :
    weight (items a target shift) w=(if w 0 then mass a+shift-target else 0)+
      ((if w (Fin.succ 0) then target+shift else 0)+weight a (fun i => w i.succ.succ)) := by
  unfold AnchorCore.items
  rw [weight_cons_data]
  change (if w 0 then mass a+shift-target else 0)+
    weight (Fin.cases (target+shift) a) (fun i => w i.succ)=_
  rw [weight_cons_data]

theorem forced_second {n : Nat} (a : Fin n → Nat) (target shift : Nat)
    (feasible : target≤mass a) (positive : 0<shift) (w : Model (items a target shift)) :
    w.val (Fin.succ 0)=true := by
  have good := (truth_iff (items a target shift) w.val).mp w.property
  have equation := good.2
  rw [mass_items a target shift feasible] at equation
  rw [weight_items,good.1] at equation
  simp only [Bool.false_eq_true,ite_false,Nat.zero_add] at equation
  have bound := selected_bound a (fun i => w.val i.succ.succ)
  cases second : w.val (Fin.succ 0)
  · simp only [second,Bool.false_eq_true,ite_false,Nat.zero_add] at equation
    omega
  · rfl

theorem encode_valid {n : Nat} (a : Fin n → Nat) (target shift : Nat)
    (feasible : target≤mass a) (w : Fin n → Bool) (good : weight a w=target) :
    truth (items a target shift) (encode w)=true := by
  apply (truth_iff _ _).mpr
  refine ⟨rfl,?_⟩
  rw [mass_items a target shift feasible]
  change 2*weight (items a target shift) (Fin.cases false (Fin.cases true (complement w)))=2*(mass a+shift)
  rw [weight_items]
  simp only [Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true,ite_false,ite_true,Nat.zero_add]
  change 2*(target+shift+weight a (complement w))=2*(mass a+shift)
  have balance := complement_weight a w
  omega

theorem decode_valid {n : Nat} (a : Fin n → Nat) (target shift : Nat)
    (feasible : target≤mass a) (positive : 0<shift) (w : Model (items a target shift)) :
    weight a (decode w.val)=target := by
  have good := (truth_iff (items a target shift) w.val).mp w.property
  have second := forced_second a target shift feasible positive w
  have equation := good.2
  rw [mass_items a target shift feasible] at equation
  rw [weight_items,good.1,second] at equation
  simp only [Bool.false_eq_true,ite_false,ite_true,Nat.zero_add] at equation
  change 2*(target+shift+weight a (fun i => w.val i.succ.succ))=2*(mass a+shift) at equation
  have balance := complement_weight a (fun i => w.val i.succ.succ)
  change weight a (complement (fun i => w.val i.succ.succ))=target
  omega

theorem decode_encode {n : Nat} (w : Fin n → Bool) : decode (encode w)=w := by
  funext i
  simp [decode,encode,complement]

theorem encode_decode {n : Nat} (a : Fin n → Nat) (target shift : Nat)
    (feasible : target≤mass a) (positive : 0<shift) (w : Model (items a target shift)) :
    encode (decode w.val)=w.val := by
  have first := ((truth_iff _ _).mp w.property).1
  have second := forced_second a target shift feasible positive w
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact first.symm
  · refine Fin.cases ?_ (fun k => ?_) j
    · exact second.symm
    · simp [encode,decode,complement]

def witnesses {n : Nat} (a : Fin n → Nat) (target shift : Nat)
    (feasible : target≤mass a) (positive : 0<shift) :
    WitnessEquiv {w : Fin n → Bool // weight a w=target} (Model (items a target shift)) where
  encode w := ⟨encode w.val,encode_valid a target shift feasible w.val w.property⟩
  decode w := ⟨decode w.val,decode_valid a target shift feasible positive w⟩
  decode_encode w := Subtype.ext (decode_encode w.val)
  encode_decode w := Subtype.ext (encode_decode a target shift feasible positive w)

theorem positive_items {n : Nat} (a : Fin n → Nat) (target shift : Nat)
    (feasible : target≤mass a) (positive : 0<shift) (weights : ∀ i,0<a i) :
    ∀ i,0<items a target shift i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change 0<mass a+shift-target
    omega
  · refine Fin.cases ?_ (fun k => ?_) j
    · change 0<target+shift
      omega
    · exact weights k

theorem shift_minimum {n : Nat} (a : Fin n → Nat) (target shift : Nat)
    (positive : 0<shift) : ∀ i,items a target 1 i≤items a target shift i := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change mass a+1-target≤mass a+shift-target
    omega
  · refine Fin.cases ?_ (fun k => Nat.le_refl _) j
    · change target+1≤target+shift
      omega

def extra {n : Nat} : Fin (n+2) → Bool := Fin.cases false (Fin.cases false (fun _ => true))

theorem all_selected {n : Nat} (a : Fin n → Nat) : weight a (fun _ => true)=mass a := by
  have general (xs : List (Fin n)) : LinearPairs.naturalValue xs a (fun _ => true)=(xs.map a).sum := by
    induction xs with
    | nil => rfl
    | cons i rest ih => simp [LinearPairs.naturalValue,ih]
  exact general (List.finRange n)

theorem zero_shift_extra {n : Nat} (a : Fin n → Nat) (target : Nat) (feasible : target≤mass a) :
    truth (items a target 0) extra=true := by
  apply (truth_iff _ _).mpr
  refine ⟨rfl,?_⟩
  rw [mass_items a target 0 feasible]
  rw [weight_items]
  simp only [AnchorCore.extra,Fin.cases_zero,Fin.cases_succ,Bool.false_eq_true,ite_false,Nat.zero_add]
  change 2*weight a (fun _ => true)=2*(mass a+0)
  rw [all_selected,Nat.add_zero]

theorem zero_shift_not_image {n : Nat} (w : Fin n → Bool) : encode w≠extra := by
  intro same
  have second := congrFun same (Fin.succ 0)
  change true=false at second
  contradiction

end NPFormal.AnchorCore
