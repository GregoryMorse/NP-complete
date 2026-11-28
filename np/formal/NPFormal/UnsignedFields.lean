import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.UnsignedFields

def field : List Nat → Nat
  | [] => 1
  | value::rest => max (BinaryWidths.width value) (field rest)

theorem positive (values : List Nat) : 0<field values := by
  cases values with
  | nil => decide
  | cons value rest =>
    exact Nat.lt_of_lt_of_le (BinaryWidths.positive value) (Nat.le_max_left _ _)

theorem fits (values : List Nat) : ∀ value∈values, value<2^(field values) := by
  induction values with
  | nil => simp
  | cons value rest ih =>
    intro x member
    rcases List.mem_cons.mp member with same | later
    · subst x
      exact Nat.lt_of_lt_of_le (BinaryWidths.fits value)
        (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_max_left _ _))
    · exact Nat.lt_of_lt_of_le (ih x later)
        (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_max_right _ _))

theorem minimum (values : List Nat) (bits : Nat) (legal : 0<bits)
    (capacity : ∀ value∈values, value<2^bits) : field values≤bits := by
  induction values with
  | nil => change 1≤bits;omega
  | cons value rest ih =>
    exact Nat.max_le.mpr ⟨BinaryWidths.minimum value bits legal (capacity value (by simp)),
      ih (fun x member => capacity x (by simp [member]))⟩

theorem width_mono (a b : Nat) (order : a≤b) : BinaryWidths.width a≤BinaryWidths.width b :=
  BinaryWidths.minimum a _ (BinaryWidths.positive b) (Nat.lt_of_le_of_lt order (BinaryWidths.fits b))

theorem width_max (a b : Nat) :
    BinaryWidths.width (max a b)=max (BinaryWidths.width a) (BinaryWidths.width b) := by
  rcases Nat.le_total a b with order | order
  · rw [Nat.max_eq_right order,Nat.max_eq_right (width_mono a b order)]
  · rw [Nat.max_eq_left order,Nat.max_eq_left (width_mono b a order)]

def maximum : List Nat → Nat
  | [] => 0
  | value::rest => max value (maximum rest)

theorem field_eq_width_maximum (values : List Nat) : field values=BinaryWidths.width (maximum values) := by
  induction values with
  | nil => exact BinaryWidths.zero.symm
  | cons value rest ih => simp only [field,maximum,ih,width_max]

theorem field_append (left right : List Nat) : field (left++right)=max (field left) (field right) := by
  induction left with
  | nil => have := positive right;change field right=max 1 (field right);omega
  | cons value rest ih =>
    change max (BinaryWidths.width value) (field (rest++right))=
      max (max (BinaryWidths.width value) (field rest)) (field right)
    rw [ih,Nat.max_assoc]

end NPFormal.UnsignedFields
