import NPFormal.Numeric.MarkerFrame
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ArithmeticScale
open PartitionCore

def scaled {n : Nat} (a : Fin n → Nat) (d : Nat) : Fin n → Nat := fun i => d*a i

theorem mass_scaled {n : Nat} (a : Fin n → Nat) (d : Nat) : mass (scaled a d)=d*mass a := by
  have general (xs : List (Fin n)) : (xs.map (scaled a d)).sum=d*(xs.map a).sum := by
    induction xs with
    | nil => simp
    | cons i rest ih => simp only [List.map_cons,List.sum_cons,scaled,ih,Nat.mul_add]
  exact general (List.finRange n)

theorem weight_scaled {n : Nat} (a : Fin n → Nat) (d : Nat) (w : Fin n → Bool) :
    weight (scaled a d) w=d*weight a w := by
  have general (xs : List (Fin n)) : LinearPairs.naturalValue xs (scaled a d) w=
      d*LinearPairs.naturalValue xs a w := by
    induction xs with
    | nil => simp [LinearPairs.naturalValue]
    | cons i rest ih =>
      cases value : w i <;> simp [LinearPairs.naturalValue,scaled,value,Nat.mul_add] at ih ⊢ <;> omega
  exact general (List.finRange n)

def witnesses {n : Nat} (a : Fin n → Nat) (target d : Nat) (positive : 0<d) :
    WitnessEquiv {w : Fin n → Bool // weight a w=target}
      {w : Fin n → Bool // weight (scaled a d) w=d*target} :=
  (WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => by
    change weight a w=target ↔ weight (scaled a d) w=d*target
    rw [weight_scaled]
    exact ⟨congrArg (fun x => d*x),Nat.eq_of_mul_eq_mul_left positive⟩)

theorem multiple_not_succ (d u v : Nat) (large : 2≤d) : d*u≠d*v+1 := by
  intro equal
  by_cases order : u≤v
  · have bound := Nat.mul_le_mul_left d order
    omega
  · have bound := Nat.mul_le_mul_left d (show v+1≤u by omega)
    simp only [Nat.mul_add,Nat.mul_one] at bound
    omega

theorem scaled_gap {n : Nat} (a : Fin n → Nat) (target d : Nat) (large : 2≤d) :
    ∀ w,weight (scaled a d) w≠d*target+1 := by
  intro w
  rw [weight_scaled]
  exact multiple_not_succ d (weight a w) target large

theorem weight_divisible {n : Nat} (a : Fin n → Nat) (q : Nat) (divisible : ∀ i,q∣a i)
    (w : Fin n → Bool) : q∣weight a w := by
  have general (xs : List (Fin n)) : q∣LinearPairs.naturalValue xs a w := by
    induction xs with
    | nil => exact ⟨0,rfl⟩
    | cons i rest ih =>
      change q∣(if w i then a i else 0)+LinearPairs.naturalValue rest a w
      cases value : w i
      · simpa only [value,Bool.false_eq_true,ite_false,Nat.zero_add] using ih
      · simpa only [value,ite_true] using Nat.dvd_add (divisible i) ih
  exact general (List.finRange n)

theorem divisible_gap {n : Nat} (a : Fin n → Nat) (target q : Nat) (large : 2≤q)
    (itemsDivisible : ∀ i,q∣a i) (targetDivisible : q∣target) : ∀ w,weight a w≠target+1 := by
  intro w equal
  obtain ⟨u,hu⟩ := weight_divisible a q itemsDivisible w
  obtain ⟨v,hv⟩ := targetDivisible
  exact multiple_not_succ q u v large (by omega)

theorem maximum_scaled (xs : List Nat) (d : Nat) :
    UnsignedFields.maximum (xs.map (fun x => d*x))=d*UnsignedFields.maximum xs := by
  induction xs with
  | nil => simp [UnsignedFields.maximum]
  | cons a rest ih =>
    simp only [List.map_cons,UnsignedFields.maximum,ih]
    rcases Nat.le_total a (UnsignedFields.maximum rest) with order | order
    · rw [Nat.max_eq_right order,Nat.max_eq_right (Nat.mul_le_mul_left d order)]
    · rw [Nat.max_eq_left order,Nat.max_eq_left (Nat.mul_le_mul_left d order)]

end NPFormal.ArithmeticScale
