import NPFormal.PartitionCore
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.UnsignedRadix

/-- Little-endian positional evaluation, including vectors with leading zeros. -/
def value (base : Nat) : {n : Nat} → (Fin n → Nat) → Nat
  | 0, _ => 0
  | _+1, digits => digits 0 + base * value base (fun i => digits i.succ)

theorem zeroes (base n : Nat) : value base (fun _ : Fin n => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [value, ih]

theorem add {n : Nat} (base : Nat) (a b : Fin n → Nat) :
    value base (fun i => a i+b i) = value base a + value base b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [value, ih, Nat.mul_add]
    omega

theorem selected_sum {A : Type} {n : Nat} (base : Nat) (entries : List A)
    (digit : A → Fin n → Nat) (selected : A → Bool) :
    value base (fun i => LinearPairs.naturalValue entries (fun a => digit a i) selected) =
      LinearPairs.naturalValue entries (fun a => value base (digit a)) selected := by
  induction entries with
  | nil => exact zeroes base n
  | cons a rest ih =>
    cases flag : selected a with
    | false => simpa [LinearPairs.naturalValue, flag] using ih
    | true =>
      simp only [LinearPairs.naturalValue, List.map_cons, List.sum_cons, flag, ite_true]
      exact (add base _ _).trans (congrArg (value base (digit a) + ·) ih)

theorem weight {n m : Nat} (base : Nat) (digits : Fin n → Fin m → Nat) (w : Fin n → Bool) :
    PartitionCore.weight (fun i => value base (digits i)) w =
      value base (fun j => PartitionCore.weight (fun i => digits i j) w) :=
  (selected_sum base (List.finRange n) digits w).symm

theorem capacity {n : Nat} (base : Nat) (digits : Fin n → Nat)
    (fits : ∀ i, digits i<base) : value base digits<base^n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have tail := ih (fun i => digits i.succ) (fun i => fits i.succ)
    have step := Nat.mul_le_mul_left base (Nat.succ_le_of_lt tail)
    rw [Nat.mul_succ] at step
    change digits 0 + base*value base (fun i => digits i.succ) < base^(n+1)
    rw [Nat.pow_succ, Nat.mul_comm (base^n) base]
    have head := fits 0
    omega

theorem injective {n : Nat} (base : Nat) (positive : 0<base) (left right : Fin n → Nat)
    (fitLeft : ∀ i,left i<base) (fitRight : ∀ i,right i<base)
    (same : value base left=value base right) : left=right := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    have head := congrArg (fun v => v%base) same
    simp only [value, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (fitLeft 0),
      Nat.mod_eq_of_lt (fitRight 0)] at head
    have tail := congrArg (fun v => v/base) same
    simp only [value, Nat.add_mul_div_left _ _ positive, Nat.div_eq_of_lt (fitLeft 0),
      Nat.div_eq_of_lt (fitRight 0), Nat.zero_add] at tail
    have tails := ih _ _ (fun i => fitLeft i.succ) (fun i => fitRight i.succ) tail
    funext i
    exact Fin.cases head (fun j => congrFun tails j) i

theorem place {n : Nat} (base : Nat) (index : Fin n) (digit : Nat) :
    value base (fun i => if i=index then digit else 0) = digit * base^index.val := by
  induction n with
  | zero => exact Fin.elim0 index
  | succ n ih =>
    refine Fin.cases ?_ (fun index => ?_) index
    · have tail : (fun i : Fin n => if i.succ=0 then digit else 0) = fun _ => 0 := by
        funext i
        simp only [Fin.succ_ne_zero, ite_false]
      simp [value, tail, zeroes]
    · simp only [value, Ne.symm (Fin.succ_ne_zero index), ite_false, Nat.zero_add, Fin.succ_inj, ih,
        Fin.val_succ, Nat.pow_succ]
      ac_rfl

end NPFormal.UnsignedRadix
