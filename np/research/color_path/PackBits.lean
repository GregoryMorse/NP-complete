import Std
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

/-- One bit per point in a product of finite sets. A stripe tests one
    coordinate, so intersections can impose independent restrictions. -/
def ones (n : Nat) := (1 <<< n) - 1

theorem ones_pow (n : Nat) : ones n = 2^n-1 := by simp [ones,Nat.shiftLeft_eq]

def tile (w m : Nat) : Nat → Nat
 | 0 => 0
 | n+1 => 2^w * tile w m n + m

theorem geom (w n : Nat) :
    tile w 1 n * ones w = ones (w*n) := by
  induction n with
  | zero => simp [tile,ones_pow]
  | succ n ih =>
    rw [tile,Nat.add_mul,Nat.mul_assoc,ih,Nat.one_mul,Nat.mul_succ,ones_pow,ones_pow,ones_pow,
      Nat.pow_add,Nat.mul_sub_one,Nat.mul_comm (2^w) (2^(w*n))]
    have a := Nat.two_pow_pos w
    have le : 2^w ≤ 2^(w*n) * 2^w :=
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
    omega

theorem repeat_eq (w n m : Nat) (hw : 0 < w) :
    m * (ones (w*n) / ones w) = tile w m n := by
  have pos : ones w ≠ 0 := by
    have := Nat.pow_lt_pow_right (a:=2) (m:=0) (n:=w) (by decide) hw
    rw [ones_pow]; omega
  rw [← Nat.eq_div_of_mul_eq_left pos (geom w n)]
  induction n with
  | zero => simp [tile]
  | succ n ih =>
    rw [tile,tile,Nat.mul_add,Nat.mul_left_comm m (2^w),ih,Nat.mul_one]

theorem test_tile (w n m : Nat) (fit : m < 2^w) (j r : Nat) (hj : j<n) (hr : r<w) :
    (tile w m n).testBit (w*j+r) = m.testBit r := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [tile,Nat.testBit_two_pow_mul_add _ fit]
    cases j with
    | zero => simp [hr]
    | succ j =>
      have e : w*(j+1)+r = (w*j+r)+w := by rw [Nat.mul_succ]; omega
      rw [e,ite_eq_right (by omega),Nat.add_sub_cancel]
      exact ih j (by omega)

variable {α : Type}

def blocks (p : α → Bool) (shift : Nat) (xs : List α) : Nat :=
  xs.foldr (fun t m => (m <<< shift) ||| (if p t then ones shift else 0)) 0

theorem blocks_bounded (p : α → Bool) (s : Nat) (xs : List α) :
    blocks p s xs < 2^(s * xs.length) := by
  induction xs with
  | nil => simp [blocks]
  | cons a xs ih =>
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [List.length_cons,Nat.mul_succ] at hi
    change ((blocks p s xs <<< s) ||| (if p a then ones s else 0)).testBit i = false
    have size : blocks p s xs < 2^(i-s) := Nat.lt_of_lt_of_le ih
      (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_lt_two_pow size]
    split <;> simp [ones_pow,Nat.testBit_two_pow_sub_one,show ¬i<s by omega]

theorem test_blocks (p : α → Bool) (s : Nat) (xs : List α) (j r : Nat)
    (hj : j<xs.length) (hr : r<s) :
    (blocks p s xs).testBit (s*j+r) = p xs[j] := by
  induction xs generalizing j with
  | nil => simp at hj
  | cons x xs ih =>
    change ((blocks p s xs <<< s) ||| (if p x then ones s else 0)).testBit (s*j+r) = _
    rw [Nat.testBit_or,Nat.testBit_shiftLeft]
    cases j with
    | zero =>
      cases h : p x <;> simp [h,ones_pow,Nat.testBit_two_pow_sub_one,hr,Nat.not_le.mpr hr]
    | succ j =>
      have e : s*(j+1)+r = (s*j+r)+s := by rw [Nat.mul_succ]; omega
      rw [e,Nat.add_sub_cancel,ih j (by simpa using hj)]
      cases h : p x <;> simp [h,ones_pow,Nat.testBit_two_pow_sub_one,show ¬s*j+r+s<s by omega]

def stripe (xs : List α) (size : Nat) (p : α → Bool) (s : Nat) : Nat :=
  blocks p s xs * (ones size / ones (s*xs.length))

theorem test_stripe {xs : List α} {s size : Nat} {index : Nat} (p : α → Bool)
    (j : Fin xs.length) (hi : index<size) (spos : 0<s) (width : s*xs.length ∣ size)
    (atIndex : (index/s)%xs.length = j.val) :
    (stripe xs size p s).testBit index = p xs[j] := by
  have xp : 0<xs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have big := Nat.mul_pos spos xp
  obtain ⟨n,eq⟩ := width
  rw [stripe,eq,repeat_eq _ _ _ big]
  let q := (index/s)/xs.length
  have high : q < n := by
    rw [eq] at hi
    unfold q
    rw [Nat.div_div_eq_div_mul]
    exact Nat.div_lt_of_lt_mul hi
  have low := Nat.mod_lt index spos
  have place : index = s*xs.length*q + (s*j.val+index%s) := by
    have a := Nat.div_add_mod (index/s) xs.length
    rw [atIndex] at a
    have h := Nat.div_add_mod index s
    rw [← a,Nat.mul_add,← Nat.mul_assoc] at h
    exact (h.symm.trans (Nat.add_assoc _ _ _))
  have small : s*j.val+index%s < s*xs.length := by
    have le := Nat.mul_le_mul_left s j.isLt
    rw [Nat.mul_succ] at le
    omega
  conv => lhs; arg 2; rw [place]
  rw [test_tile _ _ _ (blocks_bounded _ _ _) _ _ high small,test_blocks _ _ _ _ _ j.isLt low]
  rfl

end TernaryColor.Packed
