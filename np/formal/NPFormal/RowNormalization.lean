import NPFormal.BooleanSwitch
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

/- Shared signed-row normalization for the clausal ILP frontend. -/
namespace NPFormal.RowNormalization
open IntegerSums BinaryILP BooleanSwitch

def negative (a : Int) : Int := if a < 0 then -a else 0
def positive (a : Int) : Int := if 0 < a then a else 0
def weight (a : Int) : Int := if a < 0 then -a else a
def leLiteral (a : Int) (x : Bool) : Bool := if a < 0 then !x else x
def geLiteral (a : Int) (x : Bool) : Bool := if 0 < a then !x else x

theorem positive_eq (a : Int) : positive a = a + negative a := by
  unfold positive negative
  split <;> split <;> omega

theorem weight_nonnegative (a : Int) : 0 ≤ weight a := by
  unfold weight
  split <;> omega

theorem le_term (a : Int) (x : Bool) :
    weight a * bit (leLiteral a x) = a * bit x + negative a := by
  cases x <;> by_cases sign : a < 0 <;>
    simp [weight,leLiteral,negative,bit,sign] <;> omega

theorem ge_term (a : Int) (x : Bool) :
    weight a * bit (geLiteral a x) + a * bit x = positive a := by
  cases x <;> by_cases neg : a < 0 <;> by_cases pos : 0 < a <;>
    simp [weight,geLiteral,positive,bit,neg,pos] <;> omega

theorem switched_negative (a : Int) (t : Bool) :
    negative (if t then -a else a) = negative a + a * bit t := by
  cases t <;> by_cases neg : a < 0 <;> by_cases pos : 0 < a <;>
    simp [negative,bit,neg,pos] <;> omega

theorem switched_positive (a : Int) (t : Bool) :
    positive (if t then -a else a) = positive a - a * bit t := by
  rw [positive_eq,positive_eq,switched_negative]
  cases t <;> simp [bit] <;> omega

theorem switched_weight (a : Int) (t : Bool) :
    weight (if t then -a else a) = weight a := by
  cases t <;> by_cases neg : a < 0 <;> by_cases pos : 0 < a <;>
    simp [weight,neg,pos] <;> omega

def negativeBias {A : Type} (xs : List A) (a : A → Int) : Int :=
  total xs (fun i => negative (a i))

def positiveBias {A : Type} (xs : List A) (a : A → Int) : Int :=
  total xs (fun i => positive (a i))

def leValue {A : Type} (xs : List A) (a : A → Int) (w : A → Bool) : Int :=
  total xs (fun i => weight (a i) * bit (leLiteral (a i) (w i)))

def geValue {A : Type} (xs : List A) (a : A → Int) (w : A → Bool) : Int :=
  total xs (fun i => weight (a i) * bit (geLiteral (a i) (w i)))

theorem le_value {A : Type} (xs : List A) (a : A → Int) (w : A → Bool) :
    leValue xs a w = dot xs a w + negativeBias xs a :=
  (total_congr xs _ _ (fun i _ => le_term (a i) (w i))).trans (total_add xs _ _)

theorem ge_value {A : Type} (xs : List A) (a : A → Int) (w : A → Bool) :
    geValue xs a w + dot xs a w = positiveBias xs a :=
  (total_add xs _ _).symm.trans
    (total_congr xs _ _ (fun i _ => ge_term (a i) (w i)))

theorem le_semantics {A : Type} (xs : List A) (a : A → Int) (b : Int) (w : A → Bool) :
    dot xs a w ≤ b ↔ leValue xs a w ≤ b + negativeBias xs a := by
  rw [le_value]
  omega

theorem ge_semantics {A : Type} (xs : List A) (a : A → Int) (b : Int) (w : A → Bool) :
    dot xs a w ≤ b ↔ positiveBias xs a - b ≤ geValue xs a w := by
  have same := ge_value xs a w
  omega

theorem negative_bias_switch {A : Type} (xs : List A) (a : A → Int) (mask : A → Bool) :
    negativeBias xs (switchedCoefficient a mask) = negativeBias xs a + dot xs a mask :=
  (total_congr xs _ _ (fun i _ => switched_negative (a i) (mask i))).trans
    (total_add xs _ _)

theorem positive_bias_switch {A : Type} (xs : List A) (a : A → Int) (mask : A → Bool) :
    positiveBias xs (switchedCoefficient a mask) = positiveBias xs a - dot xs a mask := by
  have terms := total_congr xs _ _ (fun i _ => switched_positive (a i) (mask i))
  have subtract : ∀ (ys : List A),
      total ys (fun i => positive (a i) - a i * bit (mask i)) =
        positiveBias ys a - dot ys a mask := by
    intro ys
    induction ys with
    | nil => rfl
    | cons i ys ih =>
      change positive (a i) - a i * bit (mask i) +
        total ys (fun j => positive (a j) - a j * bit (mask j)) =
        (positive (a i) + positiveBias ys a) - (a i * bit (mask i) + dot ys a mask)
      rw [ih]
      omega
  exact terms.trans (subtract xs)

theorem le_value_switch {A : Type} (xs : List A) (a : A → Int) (mask w : A → Bool) :
    leValue xs (switchedCoefficient a mask) w = leValue xs a (flip mask w) := by
  rw [le_value,le_value,negative_bias_switch,dot_affine]
  omega

theorem ge_value_switch {A : Type} (xs : List A) (a : A → Int) (mask w : A → Bool) :
    geValue xs (switchedCoefficient a mask) w = geValue xs a (flip mask w) := by
  have first := ge_value xs (switchedCoefficient a mask) w
  have second := ge_value xs a (flip mask w)
  have bias := positive_bias_switch xs a mask
  have affine := dot_affine xs a mask w
  omega

theorem ge_literal_involution (a : Int) (x : Bool) :
    geLiteral a (geLiteral a x) = x := by
  by_cases sign : 0 < a <;> simp [geLiteral,sign]

theorem row_le_semantics {n : Nat} (r : Row n) (w : Fin n → Bool) :
    r.lhs w ≤ r.rhs ↔ leValue (List.finRange n) r.coefficient w ≤
      r.rhs + negativeBias (List.finRange n) r.coefficient :=
  le_semantics _ _ _ _

theorem row_ge_semantics {n : Nat} (r : Row n) (w : Fin n → Bool) :
    r.lhs w ≤ r.rhs ↔ positiveBias (List.finRange n) r.coefficient - r.rhs ≤
      geValue (List.finRange n) r.coefficient w :=
  ge_semantics _ _ _ _

theorem normalized_bound_switch {n : Nat} (r : Row n) (mask : Fin n → Bool) :
    (switchedRow r mask).rhs + negativeBias (List.finRange n) (switchedRow r mask).coefficient =
      r.rhs + negativeBias (List.finRange n) r.coefficient := by
  change r.rhs - r.lhs mask + negativeBias _ (switchedCoefficient r.coefficient mask) = _
  rw [negative_bias_switch]
  change r.rhs - r.lhs mask + (negativeBias _ r.coefficient + r.lhs mask) = _
  omega

theorem normalized_degree_switch {n : Nat} (r : Row n) (mask : Fin n → Bool) :
    positiveBias (List.finRange n) (switchedRow r mask).coefficient - (switchedRow r mask).rhs =
      positiveBias (List.finRange n) r.coefficient - r.rhs := by
  change positiveBias _ (switchedCoefficient r.coefficient mask) - (r.rhs - r.lhs mask) = _
  rw [positive_bias_switch]
  change (positiveBias _ r.coefficient - r.lhs mask) - (r.rhs - r.lhs mask) = _
  omega

theorem row_weight_switch {n : Nat} (r : Row n) (mask : Fin n → Bool) (i : Fin n) :
    weight ((switchedRow r mask).coefficient i) = weight (r.coefficient i) :=
  switched_weight _ _

end NPFormal.RowNormalization
