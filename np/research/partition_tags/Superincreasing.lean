import Std
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionTags

/-- Each tag dominates the source mass and every earlier tag combined. -/
def Separates (bound : Nat) : List Nat → Prop
  | [] => True
  | a::rest => bound<a ∧ Separates (bound+a) rest

def tagsFrom (base : Nat) : Nat → List Nat
  | 0 => []
  | n+1 => base::tagsFrom (2*base) n

theorem tags_length (base n : Nat) : (tagsFrom base n).length=n := by
  induction n generalizing base with
  | zero => rfl
  | succ n ih => simp [tagsFrom,ih]

theorem tags_get (base n k : Nat) (inside : k<(tagsFrom base n).length) :
    (tagsFrom base n)[k]=base*2^k := by
  induction n generalizing base k with
  | zero => simp [tagsFrom] at inside
  | succ n ih =>
    cases k with
    | zero => simp [tagsFrom]
    | succ k =>
      have member : k<(tagsFrom (2*base) n).length := by
        simpa only [tagsFrom,List.length_cons,Nat.succ_lt_succ_iff] using inside
      simpa [tagsFrom,Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using ih (2*base) k member

theorem binary_separates (base n : Nat) (positive : 0<base) :
    Separates (base-1) (tagsFrom base n) := by
  induction n generalizing base with
  | zero => trivial
  | succ n ih =>
    change base-1<base ∧ Separates (base-1+base) (tagsFrom (2*base) n)
    refine ⟨by omega,?_⟩
    rw [show base-1+base=2*base-1 by omega]
    exact ih (2*base) (by omega)

/-- Every sequence in this dominance class is pointwise at least binary. -/
theorem minimum (bound : Nat) (xs : List Nat) (separated : Separates bound xs)
    (k : Nat) (inside : k<xs.length) : (bound+1)*2^k≤xs[k] := by
  induction xs generalizing bound k with
  | nil => simp at inside
  | cons a rest ih =>
    cases k with
    | zero =>
      have lower : bound+1≤a := by have := separated.1;omega
      simpa only [Nat.pow_zero,Nat.mul_one,List.getElem_cons_zero] using lower
    | succ k =>
      have member : k<rest.length := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using inside
      have tail := ih (bound+a) separated.2 k member
      have lower : 2*(bound+1)≤bound+a+1 := by have := separated.1;omega
      have scaled := Nat.mul_le_mul_right (2^k) lower
      have order := Nat.le_trans scaled tail
      simpa [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using order

theorem sum_balance (base n : Nat) : (tagsFrom base n).sum+base=base*2^n := by
  induction n generalizing base with
  | zero => simp [tagsFrom]
  | succ n ih =>
    change base+(tagsFrom (2*base) n).sum+base=base*2^(n+1)
    rw [show base*2^(n+1)=(2*base)*2^n by
      simp [Nat.pow_succ,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]]
    have tail := ih (2*base)
    omega

theorem source_separates (mass zeros : Nat) : Separates mass (tagsFrom (mass+1) zeros) := by
  simpa only [Nat.add_sub_cancel] using binary_separates (mass+1) zeros (by omega)

theorem exact_class_minimum (mass : Nat) (xs : List Nat) (separated : Separates mass xs)
    (k : Nat) (inside : k<xs.length) :
    (tagsFrom (mass+1) xs.length)[k]'(by rw [tags_length];exact inside)≤xs[k] := by
  rw [tags_get]
  exact minimum mass xs separated k inside

/-- A dominant signed tag cannot be cancelled by all smaller mass combined. -/
theorem dominant_digit (bound weight : Nat) (residual digit : Int)
    (bounded : -(bound : Int)≤residual ∧ residual≤(bound : Int))
    (large : bound<weight) (range : -1≤digit ∧ digit≤1)
    (equation : residual+(weight : Int)*digit=0) : digit=0 ∧ residual=0 := by
  have cases : digit= -1 ∨ digit=0 ∨ digit=1 := by omega
  rcases cases with negative | zero | positive
  · rw [negative] at equation
    simp only [Int.mul_neg_one] at equation
    omega
  · rw [zero] at equation
    simp only [Int.mul_zero,Int.add_zero] at equation
    exact ⟨zero,equation⟩
  · rw [positive] at equation
    simp only [Int.mul_one] at equation
    omega

def signedSum (terms : List (Nat × Int)) : Int :=
  (terms.map (fun term => (term.1 : Int)*term.2)).sum

/-- Prefix mass is absorbed into the residual; induction forces every digit. -/
theorem no_cancellation (bound : Nat) (terms : List (Nat × Int)) (residual : Int)
    (separated : Separates bound (terms.map Prod.fst))
    (digits : ∀ term∈terms, -1≤term.2 ∧ term.2≤1)
    (bounded : -(bound : Int)≤residual ∧ residual≤(bound : Int))
    (equation : residual+signedSum terms=0) :
    residual=0 ∧ ∀ term∈terms, term.2=0 := by
  induction terms generalizing bound residual with
  | nil =>
    have zero : residual=0 := by simpa [signedSum] using equation
    exact ⟨zero,by intro term member;simp at member⟩
  | cons term rest ih =>
    obtain ⟨weight,digit⟩ := term
    have digitRange := digits (weight,digit) (by simp)
    have positiveWeight : 0≤(weight : Int) := by omega
    have lower := Int.mul_le_mul_of_nonneg_left digitRange.1 positiveWeight
    have upper := Int.mul_le_mul_of_nonneg_left digitRange.2 positiveWeight
    simp only [Int.mul_neg_one,Int.mul_one] at lower upper
    have boundedNext : -((bound+weight : Nat) : Int)≤residual+(weight : Int)*digit ∧
        residual+(weight : Int)*digit≤((bound+weight : Nat) : Int) := by
      simp only [Int.natCast_add]
      omega
    have equationNext : residual+(weight : Int)*digit+signedSum rest=0 := by
      simpa only [signedSum,List.map_cons,List.sum_cons,Int.add_assoc] using equation
    have tail := ih (bound+weight) (residual+(weight : Int)*digit) separated.2
      (fun term member => digits term (by simp [member])) boundedNext equationNext
    have head := dominant_digit bound weight residual digit bounded separated.1 digitRange tail.1
    refine ⟨head.2,?_⟩
    intro term member
    rcases List.mem_cons.mp member with same | later
    · subst term
      exact head.1
    · exact tail.2 term later

theorem boolean_pair (first second : Bool) :
    (if first then (1 : Int) else 0)+(if second then (1 : Int) else 0)-1=0 ↔ second= !first := by
  cases first <;> cases second <;> decide

end NPFormal.PartitionTags
