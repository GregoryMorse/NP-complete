import NPFormal.Numeric.UnsignedRadix
import NPFormal.Numeric.PositionalDigits
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MixedRadix

/-- Evaluate little-endian digits with a separate radix at each position. -/
def value : {n : Nat} → (Fin n → Nat) → (Fin n → Nat) → Nat
  | 0, _, _ => 0
  | _+1, radix, digits => digits 0 + radix 0 * value (fun i => radix i.succ) (fun i => digits i.succ)

theorem uniform {n : Nat} (base : Nat) (digits : Fin n → Nat) :
    value (fun _ => base) digits=UnsignedRadix.value base digits := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [value,UnsignedRadix.value,ih]

theorem zeroes {n : Nat} (radix : Fin n → Nat) : value radix (fun _ => 0)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [value,ih]

theorem add {n : Nat} (radix left right : Fin n → Nat) :
    value radix (fun i => left i+right i)=value radix left+value radix right := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [value,ih,Nat.mul_add]; omega

theorem monotone {n : Nat} (smallRadix largeRadix left right : Fin n → Nat)
    (radices : ∀ i,smallRadix i≤largeRadix i) (digits : ∀ i,left i≤right i) :
    value smallRadix left≤value largeRadix right := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    exact Nat.add_le_add (digits 0) (Nat.mul_le_mul (radices 0)
      (ih _ _ _ _ (fun i => radices i.succ) (fun i => digits i.succ)))

theorem injective {n : Nat} (radix left right : Fin n → Nat)
    (positive : ∀ i,0<radix i) (fitsLeft : ∀ i,left i<radix i) (fitsRight : ∀ i,right i<radix i)
    (same : value radix left=value radix right) : left=right := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have head := congrArg (fun total => total % radix 0) same
    simp only [value,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (fitsLeft 0),
      Nat.mod_eq_of_lt (fitsRight 0)] at head
    have tail := congrArg (fun total => total / radix 0) same
    simp only [value,Nat.add_mul_div_left _ _ (positive 0),Nat.div_eq_of_lt (fitsLeft 0),
      Nat.div_eq_of_lt (fitsRight 0),Nat.zero_add] at tail
    have tailEq := ih _ _ _ (fun i => positive i.succ) (fun i => fitsLeft i.succ)
      (fun i => fitsRight i.succ) tail
    funext i
    exact Fin.cases head (congrFun tailEq) i

def clauseRadix (k : Nat) : Nat :=
  max (PositionalDigits.cap k+1) (k+PositionalDigits.cap k)

theorem target_fits (k : Nat) : PositionalDigits.cap k<clauseRadix k :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)

theorem sum_fits (k seen slack : Nat) (range : seen≤k) (fits : slack<PositionalDigits.cap k) :
    seen+slack<clauseRadix k :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt range fits) (Nat.le_max_right _ _)

theorem clause_minimum (k b : Nat) (target : PositionalDigits.cap k<b)
    (allSelected : k+(PositionalDigits.cap k-1)<b) : clauseRadix k≤b := by
  have positive : 0<PositionalDigits.cap k := Nat.two_pow_pos _
  unfold clauseRadix
  exact Nat.max_le.mpr ⟨by omega,by omega⟩

theorem slack_mono {short long : Nat} (order : short≤long) :
    PositionalDigits.slackBits short≤PositionalDigits.slackBits long :=
  PositionalDigits.slackBits_minimum _ _ (Nat.le_trans order (PositionalDigits.cap_bound long))

theorem cap_mono {short long : Nat} (order : short≤long) :
    PositionalDigits.cap short≤PositionalDigits.cap long :=
  Nat.pow_le_pow_right (by decide) (slack_mono order)

theorem radix_le_uniform {short long : Nat} (order : short≤long) :
    clauseRadix short≤PositionalDigits.base long := by
  have capacity := cap_mono order
  unfold clauseRadix PositionalDigits.base
  refine Nat.max_le.mpr ⟨?_,Nat.le_trans (Nat.add_le_add order capacity) (Nat.le_max_right _ _)⟩
  by_cases nonempty : 0<long
  · exact Nat.le_trans (by omega) (Nat.le_max_right _ _)
  · have zero : short=0 := by omega
    rw [zero]
    exact Nat.le_trans (by decide : PositionalDigits.cap 0+1≤3) (Nat.le_max_left _ _)

end NPFormal.MixedRadix
