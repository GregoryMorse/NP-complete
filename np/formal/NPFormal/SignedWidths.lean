import NPFormal.BinaryWidths
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true
namespace NPFormal.SignedWidths

def magnitude : Int → Nat
  | .ofNat n => n
  | .negSucc n => n

def fits (z : Int) (b : Nat) : Prop :=
  -(Int.ofNat (2^(b-1))) ≤ z ∧ z < Int.ofNat (2^(b-1))

instance fitsDecidable (z : Int) (b : Nat) : Decidable (fits z b) := by
  unfold fits
  infer_instance

theorem range_iff (z : Int) (b : Nat) : fits z b ↔ magnitude z < 2^(b-1) := by
  have power : 0 < 2^(b-1) := Nat.two_pow_pos _
  cases z with
  | ofNat n => simp only [fits,magnitude,Int.ofNat_eq_natCast]; omega
  | negSucc n => simp only [fits,magnitude,Int.ofNat_eq_natCast]; omega

def width (z : Int) : Nat :=
  if magnitude z=0 then 1 else BinaryWidths.width (magnitude z)+1

theorem positive (z : Int) : 0<width z := by
  unfold width; split <;> omega

theorem fits_width (z : Int) : fits z (width z) := by
  apply (range_iff z (width z)).mpr
  by_cases zero : magnitude z=0
  · simp [width,zero]
  · simpa only [width,ite_eq_right zero,Nat.add_sub_cancel] using BinaryWidths.fits (magnitude z)

theorem minimum (z : Int) (b : Nat) (legal : 0<b) (capacity : fits z b) : width z≤b := by
  have bound := (range_iff z b).mp capacity
  by_cases zero : magnitude z=0
  · simp only [width,ite_eq_left zero]
    omega
  · have enough : 2≤b := by
      by_cases large : 2≤b
      · exact large
      · have one : b=1 := by omega
        subst b
        simp only [Nat.sub_self,Nat.pow_zero] at bound
        omega
    have unsigned := BinaryWidths.minimum (magnitude z) (b-1) (by omega) bound
    simp only [width,ite_eq_right zero]
    omega

theorem unique (z : Int) (b : Nat) (legal : 0<b) (capacity : fits z b)
    (smallest : ∀ c, 0<c → fits z c → b≤c) : width z=b := by
  have left := minimum z b legal capacity
  have right := smallest (width z) (positive z) (fits_width z)
  omega

theorem fits_mono (z : Int) (a b : Nat) (order : a≤b) (capacity : fits z a) : fits z b := by
  have first := (range_iff z a).mp capacity
  have power := Nat.pow_le_pow_right (by decide : 1≤2) (Nat.sub_le_sub_right order 1)
  exact (range_iff z b).mpr (Nat.lt_of_lt_of_le first power)

theorem magnitude_formula (z : Int) :
    magnitude z=(if z<0 then (-z-1).toNat else z.toNat) := by
  cases z with
  | ofNat n => simp [magnitude,Int.ofNat_eq_natCast]; omega
  | negSucc n => simp [magnitude]

def fieldWidth : List Int → Nat
  | [] => 1
  | z::zs => max (width z) (fieldWidth zs)

theorem field_positive (zs : List Int) : 0<fieldWidth zs := by
  cases zs with
  | nil => decide
  | cons z zs =>
    have lower := Nat.le_max_left (width z) (fieldWidth zs)
    have pos := positive z
    change 0<max (width z) (fieldWidth zs)
    omega

theorem field_fits (zs : List Int) : ∀ z∈zs, fits z (fieldWidth zs) := by
  induction zs with
  | nil => simp
  | cons a zs ih =>
    intro z member
    rcases List.mem_cons.mp member with same | later
    · subst z
      exact fits_mono a _ _ (Nat.le_max_left _ _) (fits_width a)
    · exact fits_mono z _ _ (Nat.le_max_right _ _) (ih z later)

theorem field_minimum (zs : List Int) (b : Nat) (legal : 0<b)
    (capacity : ∀ z∈zs, fits z b) : fieldWidth zs≤b := by
  induction zs with
  | nil => change 1≤b; omega
  | cons a zs ih =>
    change max (width a) (fieldWidth zs)≤b
    exact Nat.max_le.mpr ⟨minimum a b legal (capacity a (by simp)),
      ih (fun z member => capacity z (by simp [member]))⟩

theorem subtract_fits (x y : Int) (b : Nat) (legal : 0<b)
    (left : fits x b) (right : fits y b) : fits (x-y) (b+1) := by
  have power : 2^b=2^(b-1)*2 := by
    calc
      2^b=2^((b-1)+1) := by congr 1; omega
      _=2^(b-1)*2 := Nat.pow_succ 2 (b-1)
  change -(Int.ofNat (2^b))≤x-y ∧ x-y<Int.ofNat (2^b)
  rw [power]
  simp only [fits,Int.ofNat_eq_natCast,Int.natCast_mul,Int.ofNat_two] at *
  omega

theorem subtract_width (x y : Int) : width (x-y)≤max (width x) (width y)+1 := by
  let b := max (width x) (width y)
  have legal : 0<b := Nat.lt_of_lt_of_le (positive x) (Nat.le_max_left _ _)
  have left := fits_mono x (width x) b (Nat.le_max_left _ _) (fits_width x)
  have right := fits_mono y (width y) b (Nat.le_max_right _ _) (fits_width y)
  exact minimum (x-y) (b+1) (by omega) (subtract_fits x y b legal left right)

end NPFormal.SignedWidths
