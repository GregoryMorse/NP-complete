import NPFormal.WordCircuits
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ValuePrecedenceBits
open WordCircuits (value)

def compareStep (high : Bool × Bool) (x y : Bool) : Bool × Bool :=
  (high.1 || (high.2 && (!x && y)), high.2 && !(x != y))

/-- A right fold on little-endian pairs visits most significant bits first. -/
def compare : List Bool → List Bool → Bool × Bool
  | x::xs,y::ys => compareStep (compare xs ys) x y
  | _,_ => (false,true)

theorem compare_spec (x y : List Bool) (width : x.length=y.length) :
    compare x y=(decide (value x<value y),decide (value x=value y)) := by
  induction x generalizing y with
  | nil =>
    have empty : y=[] := List.length_eq_zero_iff.mp width.symm
    subst y
    rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at width
    | cons b ys =>
      have tail : xs.length=ys.length := by simpa using width
      simp only [compare,ih ys tail,compareStep,value]
      apply Prod.ext
      · apply Bool.eq_iff_iff.mpr
        cases a <;> cases b <;> simp <;> omega
      · apply Bool.eq_iff_iff.mpr
        cases a <;> cases b <;> simp <;> omega

def leq (x y : List Bool) : Bool :=
  (compare x y).1 || (compare x y).2

theorem leq_spec (x y : List Bool) (width : x.length=y.length) :
    leq x y=decide (value x≤value y) := by
  rw [leq,compare_spec _ _ width]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true_iff,decide_eq_true_eq]
  omega

def bump : List Bool → Bool → List Bool
  | [],carry => [carry]
  | b::tail,carry => (b != carry)::bump tail (b && carry)

theorem bump_width (w : List Bool) (carry : Bool) : (bump w carry).length=w.length+1 := by
  induction w generalizing carry with
  | nil => rfl
  | cons b tail ih => simp [bump,ih,Nat.add_comm]

theorem bump_value (w : List Bool) (carry : Bool) :
    value (bump w carry)=value w+carry.toNat := by
  induction w generalizing carry with
  | nil => simp [bump,value]
  | cons b tail ih =>
    cases b <;> cases carry <;> simp [bump,value,ih] <;> omega

def choose (right x y : Bool) : Bool :=
  (right && y) || (!right && x)

def selectWord (right : Bool) (x y : List Bool) : List Bool :=
  List.zipWith (choose right) x y

theorem select_word (c : Bool) (x y : List Bool) (width : x.length=y.length) :
    selectWord c x y=if c then y else x := by
  induction x generalizing y with
  | nil =>
    have empty : y=[] := List.length_eq_zero_iff.mp width.symm
    subst y
    cases c <;> rfl
  | cons a xs ih =>
    cases y with
    | nil => simp at width
    | cons b ys =>
      have tail : xs.length=ys.length := by simpa using width
      change choose c a b :: selectWord c xs ys = _
      rw [ih _ tail]
      cases c <;> simp [choose]

def maxWord (x y : List Bool) : List Bool :=
  selectWord (leq x y) x y

theorem max_word (x y : List Bool) (width : x.length=y.length) :
    value (maxWord x y)=max (value x) (value y) := by
  rw [maxWord,select_word _ _ _ width,leq_spec _ _ width]
  by_cases le : value x≤value y
  · simp [le,Nat.max_eq_right le]
  · simp [le,Nat.max_eq_left (Nat.le_of_not_ge le)]

theorem different (x y : List Bool) (width : x.length=y.length) :
    (List.zipWith (fun a b => a != b) x y).any id=true ↔ x≠y := by
  induction x generalizing y with
  | nil =>
    have empty : y=[] := List.length_eq_zero_iff.mp width.symm
    subst y
    simp
  | cons a xs ih =>
    cases y with
    | nil => simp at width
    | cons b ys =>
      have tail : xs.length=ys.length := by simpa using width
      simp only [List.zipWith_cons_cons,List.any_cons,id_eq,Bool.or_eq_true_iff,ih _ tail,
        List.cons.injEq,ne_eq]
      cases a <;> cases b <;> simp

theorem value_append_zero (w : List Bool) : value (w++[false])=value w := by
  induction w with
  | nil => rfl
  | cons b tail ih => simp [value,ih]

theorem value_append_zeros (w : List Bool) (k : Nat) :
    value (w++List.replicate k false)=value w := by
  induction w with
  | nil =>
    induction k with
    | zero => rfl
    | succ k ih => simpa [List.replicate_succ,value] using congrArg (2*·) ih
  | cons b tail ih => simp [value,ih]

theorem value_injective (x y : List Bool) (width : x.length=y.length) (same : value x=value y) : x=y := by
  induction x generalizing y with
  | nil => exact List.length_eq_zero_iff.mp width.symm |>.symm
  | cons a xs ih =>
    cases y with
    | nil => simp at width
    | cons b ys =>
      have tail : xs.length=ys.length := by simpa using width
      simp only [value] at same
      cases a <;> cases b <;> simp at same ⊢
      all_goals first | omega | exact ih _ tail (by omega)

end NPFormal.ValuePrecedenceBits
