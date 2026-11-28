import NPFormal.ILPCountBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.LinearPairs
open GadgetSubstitution BinaryILP

theorem dot_neg {A : Type} (xs : List A) (a : A → Int) (w : A → Bool) :
    IntegerSums.dot xs (fun i => -a i) w= -IntegerSums.dot xs a w := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    change (-a i)*IntegerSums.bit (w i)+IntegerSums.dot rest (fun j => -a j) w=
      -(a i*IntegerSums.bit (w i)+IntegerSums.dot rest a w)
    rw [ih,Int.neg_add,Int.neg_mul]

/-- One shared signed-row construction covers equality and knapsack bounds. -/
def output {n : Nat} (upper lower : Fin n → Int) (ceiling floor : Int) : Instance :=
  pack n [⟨upper,ceiling⟩,⟨fun i => -lower i,-floor⟩]

def source {n : Nat} (upper lower : Fin n → Int) (ceiling floor : Int)
    (w : Fin n → Bool) : Bool :=
  decide (IntegerSums.dot (List.finRange n) upper w≤ceiling) &&
    decide (floor≤IntegerSums.dot (List.finRange n) lower w)

theorem semantics {n : Nat} (upper lower : Fin n → Int) (ceiling floor : Int)
    (w : Fin n → Bool) : accepts (output upper lower ceiling floor) w ↔
      source upper lower ceiling floor w=true := by
  simp [output,pack,accepts,Row.lhs,dot_neg,source,decide_eq_true_eq]
  intro _
  constructor
  · exact of_decide_eq_true
  · exact decide_eq_true

def witnesses {n : Nat} (upper lower : Fin n → Int) (ceiling floor : Int) :
    WitnessEquiv {w : Fin n → Bool // source upper lower ceiling floor w=true}
      (Solutions problem (output upper lower ceiling floor)) :=
  (WitnessEquiv.refl (Fin n → Bool)).restrict _ _
    (fun w => (semantics upper lower ceiling floor w).symm)

theorem count_eq {n : Nat} (upper lower : Fin n → Int) (ceiling floor : Int) :
    ILPCountBounds.models (output upper lower ceiling floor)=
      ((CanonicalColumns.columns n).values.filter
        (source upper lower ceiling floor)).length := by
  classical
  letI : BEq (Solutions problem (output upper lower ceiling floor)) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Solutions problem (output upper lower ceiling floor)) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have counted := witness_count_eq (witnesses upper lower ceiling floor)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n)
      (source upper lower ceiling floor))
    (ILPCountBounds.modelEnumeration (output upper lower ceiling floor))
  simpa only [FiniteModels.filterEnumeration_length,ILPCountBounds.modelEnumeration_length] using counted.symm

def naturalValue {A : Type} (xs : List A) (a : A → Nat) (w : A → Bool) : Nat :=
  (xs.map (fun i => if w i then a i else 0)).sum

theorem naturalValue_int {A : Type} (xs : List A) (a : A → Nat) (w : A → Bool) :
    (naturalValue xs a w : Int)=IntegerSums.dot xs (fun i => (a i : Int)) w := by
  induction xs with
  | nil => rfl
  | cons i rest ih =>
    cases flag : w i <;>
      simp [naturalValue,IntegerSums.dot,IntegerSums.total,IntegerSums.bit,flag] at ih ⊢ <;> omega

def subsetSum {n : Nat} (items : Fin n → Nat) (target : Nat) : Instance :=
  output (fun i => (items i : Int)) (fun i => (items i : Int)) target target

theorem subsetSum_semantics {n : Nat} (items : Fin n → Nat) (target : Nat) (w : Fin n → Bool) :
    accepts (subsetSum items target) w ↔ naturalValue (List.finRange n) items w=target := by
  unfold subsetSum
  rw [semantics]
  simp only [source,Bool.and_eq_true,decide_eq_true_eq]
  rw [← naturalValue_int]
  omega

def knapsack {n : Nat} (weights profits : Fin n → Nat) (capacity goal : Nat) : Instance :=
  output (fun i => (weights i : Int)) (fun i => (profits i : Int)) capacity goal

theorem knapsack_semantics {n : Nat} (weights profits : Fin n → Nat) (capacity goal : Nat)
    (w : Fin n → Bool) : accepts (knapsack weights profits capacity goal) w ↔
      naturalValue (List.finRange n) weights w≤capacity ∧ goal≤naturalValue (List.finRange n) profits w := by
  unfold knapsack
  rw [semantics]
  simp only [source,Bool.and_eq_true,decide_eq_true_eq]
  rw [← naturalValue_int,← naturalValue_int]
  omega

theorem parameters {n : Nat} (upper lower : Fin n → Int) (ceiling floor : Int) :
    (output upper lower ceiling floor).n=n ∧ (output upper lower ceiling floor).rows.length=2 ∧
      (output upper lower ceiling floor).coefficientBits=
        SignedWidths.fieldWidth (((List.finRange n).map upper)++((List.finRange n).map (fun i => -lower i))) ∧
      (output upper lower ceiling floor).rhsBits=SignedWidths.fieldWidth [ceiling,-floor] := by
  simp [output,pack,coefficientData,rhsData]

theorem nonzeros {n : Nat} (upper lower : Fin n → Int) (ceiling floor : Int) :
    BinaryILP.nonzeros (output upper lower ceiling floor)=
      ((List.finRange n).filter (fun i => decide (upper i≠0))).length+
      ((List.finRange n).filter (fun i => decide (lower i≠0))).length := by
  simp [BinaryILP.nonzeros,output,pack,rowNonzeros]

theorem payload {n : Nat} (upper lower : Fin n → Int) (ceiling floor : Int) :
    BinaryILP.payload (output upper lower ceiling floor)=
      2*n*(output upper lower ceiling floor).coefficientBits+
        2*(output upper lower ceiling floor).rhsBits := by
  simp only [BinaryILP.payload,(parameters upper lower ceiling floor).1,
    (parameters upper lower ceiling floor).2.1]
  rw [Nat.mul_comm n 2]

end NPFormal.LinearPairs
