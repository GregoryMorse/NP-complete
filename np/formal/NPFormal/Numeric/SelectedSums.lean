import NPFormal.BitCodes
import NPFormal.PartitionCore
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SelectedSums
open LinearPairs

theorem permutation_mass {xs ys : List Nat} (h : xs.Perm ys) : xs.sum=ys.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp only [List.sum_cons,ih]
  | swap _ _ _ => simp only [List.sum_cons]; omega
  | trans _ _ ihLeft ihRight => exact ihLeft.trans ihRight

theorem reindex {A : Type} {n : Nat} (e : WitnessEquiv A (Fin n)) (items : Enumeration A)
    (coeff : A → Nat) (selected : Fin n → Bool) :
    PartitionCore.weight (fun i => coeff (e.decode i)) selected =
      naturalValue items.values coeff (fun a => selected (e.encode a)) := by
  let coded := items.map e
  have same : (List.finRange n).Perm coded.values :=
    (List.perm_ext_iff_of_nodup (List.nodup_finRange n) coded.nodup).mpr
      (fun _ => ⟨fun _ => coded.complete _,fun _ => List.mem_finRange _⟩)
  have congr := permutation_mass (same.map (fun i => if selected i then coeff (e.decode i) else 0))
  simpa only [PartitionCore.weight,naturalValue,coded,Enumeration.map,List.map_map,Function.comp_def,
    e.decode_encode] using congr

theorem add {A : Type} (xs : List A) (a b : A → Nat) (w : A → Bool) :
    naturalValue xs (fun i => a i+b i) w=naturalValue xs a w+naturalValue xs b w := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases selected : w i <;>
      simp only [naturalValue,List.map_cons,List.sum_cons,selected,Bool.false_eq_true,ite_true,ite_false] at ih ⊢ <;>
      omega

theorem zeroes {A : Type} (xs : List A) (w : A → Bool) : naturalValue xs (fun _ => 0) w=0 := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    simpa [naturalValue] using ih

theorem point {A : Type} [DecidableEq A] (xs : List A) (nodup : xs.Nodup)
    (a : A) (value : Nat) (w : A → Bool) :
    naturalValue xs (fun i => if i=a then value else 0) w =
      if a ∈ xs ∧ w a=true then value else 0 := by
  induction xs with
  | nil => simp [naturalValue]
  | cons i rest ih =>
    have restNodup := (List.nodup_cons.mp nodup).2
    have tail := ih restNodup
    unfold naturalValue at tail ⊢
    simp only [List.map_cons,List.sum_cons]
    rw [tail]
    by_cases equal : i=a
    · subst i
      have fresh := (List.nodup_cons.mp nodup).1
      simp [fresh]
    · simp [equal,Ne.symm equal]

theorem occurrences {A L : Type} [DecidableEq A] (catalogue : Enumeration A)
    (rows : List L) (entry : L → A) (selected : A → Bool) :
    naturalValue catalogue.values (fun a => rows.countP (fun l => decide (entry l=a))) selected =
      rows.countP (fun l => selected (entry l)) := by
  induction rows with
  | nil => exact zeroes catalogue.values selected
  | cons l rest ih =>
    have coefficient :
        (fun a => (l::rest).countP (fun x => decide (entry x=a))) =
          fun a => (if a=entry l then 1 else 0)+rest.countP (fun x => decide (entry x=a)) := by
      funext a
      by_cases equal : a=entry l
      · simp [equal,Nat.add_comm]
      · simp [equal,Ne.symm equal]
    rw [coefficient,add,point _ catalogue.nodup,ih]
    cases flag : selected (entry l) <;>
      simp [catalogue.complete _,flag,Nat.add_comm]

theorem binary {q : Nat} (w : Fin q → Bool) :
    naturalValue (List.finRange q) (fun i => 2^i.val) w=BitCodes.encode q w := by
  induction q with
  | zero => rfl
  | succ q ih =>
    unfold naturalValue at ih ⊢
    rw [List.finRange_succ_last,List.map_append,List.sum_append_nat]
    simp only [List.map_map,Function.comp_def,Fin.val_castSucc,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Nat.add_zero,Fin.val_last,BitCodes.encode]
    rw [ih]

theorem mapped {A B : Type} (xs : List A) (f : A → B) (weight : B → Nat) (w : B → Bool) :
    naturalValue (xs.map f) weight w=naturalValue xs (weight ∘ f) (w ∘ f) := by
  simp [naturalValue,List.map_map,Function.comp_def]

theorem appended {A : Type} (xs ys : List A) (weight : A → Nat) (w : A → Bool) :
    naturalValue (xs++ys) weight w=naturalValue xs weight w+naturalValue ys weight w := by
  simp [naturalValue]

theorem fiber {A B : Type} [DecidableEq A] (left : Enumeration A) (right : Enumeration B)
    (atKey : A) (coeff : B → Nat) (w : A × B → Bool) :
    naturalValue (left.product right).values (fun x => if x.1=atKey then coeff x.2 else 0) w =
      naturalValue right.values coeff (fun b => w (atKey,b)) := by
  let total := naturalValue right.values coeff (fun b => w (atKey,b))
  have step (xs : List A) :
      naturalValue (xs.flatMap (fun a => right.values.map (fun b => (a,b))))
        (fun x => if x.1=atKey then coeff x.2 else 0) w =
      naturalValue xs (fun a => if a=atKey then total else 0) (fun _ => true) := by
    induction xs with
    | nil => rfl
    | cons a rest ih =>
      rw [List.flatMap_cons,appended,mapped,ih]
      by_cases same : a=atKey
      · subst a
        simp [total, naturalValue]
      · simp [same, naturalValue, List.map_const']
  rw [Enumeration.product,step,point _ left.nodup]
  simp [left.complete,total]

end NPFormal.SelectedSums
