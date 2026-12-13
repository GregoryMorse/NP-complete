import PackFour
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

abbrev Pick := Nat → Fin ext.length

def index (d : Pick) := (d 0).val + 28*(d 1).val + 784*(d 2).val + 21952*(d 3).val
def contact (d : Pick) (i : Nat) := ext[d i]

theorem fit_index (d : Pick) : index d < k^4 := by
  have a : (d 0).val < 28 := (d 0).isLt
  have b : (d 1).val < 28 := (d 1).isLt
  have c : (d 2).val < 28 := (d 2).isLt
  have e : (d 3).val < 28 := (d 3).isLt
  unfold index
  change _ < 614656
  omega

theorem bit_column (d : Pick) (p : List Nat → Bool) (i : Nat) (bound : i<4) :
    (column p i).testBit (index d) = p (contact d i) := by
  apply test_stripe p (d i) (fit_index d)
  · exact Nat.pow_pos (by decide)
  · rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> decide
  · have a : (d 0).val < 28 := (d 0).isLt
    have b : (d 1).val < 28 := (d 1).isLt
    have c : (d 2).val < 28 := (d 2).isLt
    have e : (d 3).val < 28 := (d 3).isLt
    change index d / 28^i % 28 = (d i).val
    unfold index
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 by omega) with rfl|rfl|rfl|rfl <;> omega

def agrees (d : Pick) (r : Row) (i : Nat) (c : Color) :=
  (contact d i).all fun j => base r j != c

theorem bit_lookup (d : Pick) (r : Row) (i : Nat) (bound : i<4) (c : Color) :
    (lookup r i c).testBit (index d) = agrees d r i c := by
  have same : lookup r i c = avail r i c := by
    rcases (by decide : ∀ a : Color, a=0 ∨ a=1 ∨ a=2) c with rfl|rfl|rfl <;> rfl
  rw [same,avail,bit_column _ _ _ bound]
  rfl

def accept (d : Pick) (r : Row) (w : Word) : Bool :=
  agrees d r 0 (w 6) && agrees d r 1 (w 7) && agrees d r 2 (w 8) && agrees d r 3 (w 9)

theorem bit_space (d : Pick) (r : Row) (w : Word) :
    (space r w).testBit (index d) = accept d r w := by
  simp only [space,Nat.testBit_and,bit_lookup d r 0 (by decide),bit_lookup d r 1 (by decide),
    bit_lookup d r 2 (by decide),bit_lookup d r 3 (by decide),accept]

def total (d : Pick) (g : Graph) (r : Row) :=
  (inventory fourNodes g reject).countP (accept d r)

theorem bit_covered (d : Pick) (r : Row) (g : Graph) :
    ((covered g r).1.testBit (index d) = true ↔ 0 < total d g r) ∧
    ((covered g r).2.testBit (index d) = true ↔ 1 < total d g r) := by
  unfold covered total
  generalize inventory fourNodes g reject = xs
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      ih.1,ih.2,bit_space,List.countP_cons]
    cases h : accept d r a <;> simp only [Bool.false_eq_true,or_false,false_or,and_false,
      ite_false,ite_true,and_true,or_true,true_iff,Nat.add_zero,iff_self,true_and] <;> omega

def external : Nat → Pick → Nat
 | 0,_ => 0
 | i+1,d => external i d + (contact d i).length

theorem bit_full (d : Pick) : (ones (k^4)).testBit (index d) = true := by
  rw [ones_pow,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (fit_index d)

theorem bit_budget (d : Pick) (n cap : Nat) (bound : n ≤ 4) (cost : external n d ≤ cap) :
    (budget n cap).testBit (index d) = true := by
  induction n generalizing cap with
  | zero => exact bit_full d
  | succ i ih =>
    have fit : i < 4 := bound
    let size := (contact d i).length
    have small : size < 5 :=
      (by decide : ∀ t ∈ ext, t.length < 5) _ (List.getElem_mem (d i).isLt)
    have add : external i d + size ≤ cap := cost
    have step := ih (cap-size) (by omega) (by omega)
    rw [budget]
    have contained := List.mem_range.mpr small
    generalize List.range 5 = xs at *
    induction xs with
    | nil => simp at contained
    | cons j xs tail =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp contained with eq|mem
      · subst j
        rw [ite_eq_left (by omega),Nat.testBit_or,Nat.testBit_and,meets,bit_column d _ _ fit,step]
        simp [size]
      · split
        · rw [Nat.testBit_or,tail mem]; simp
        · exact tail mem

theorem bit_all (d : Pick) (xs : List Row) (m : Row → Nat)
    (h : ∀ r ∈ xs, (m r).testBit (index d) = true) :
    (xs.foldr (fun r z => m r &&& z) (ones (k^4))).testBit (index d) = true := by
  induction xs with
  | nil => exact bit_full d
  | cons x xs ih =>
    rw [List.foldr_cons,Nat.testBit_and,h x (by simp),ih (fun r hr => h r (List.mem_cons_of_mem _ hr))]
    rfl

theorem consequence (d : Pick) (g : Graph) (b : Row) (yes : ok g b = true)
    (no : total d g b = 0) :
    (¬ ∀ r, r≠b → 1 < total d g r) ∧
    ((∀ r, r≠b → total d g r = 1) → 11 ≤ external 4 d + g.length) := by
  have hit := congrArg (fun z : Nat => z.testBit (index d)) (eq_of_beq yes)
  have miss : (covered g b).1.testBit (index d) = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,(bit_covered _ _ _).1,no]
    decide
  simp only [Nat.testBit_and,Nat.testBit_or,miss,Bool.and_false] at hit
  constructor
  · intro h
    have force : (must g b).testBit (index d) = true := by
      apply bit_all d _ (fun r => (covered g r).2)
      intro r m
      exact (bit_covered d r g).2.mpr (h r (by simpa using (List.mem_filter.mp m).2))
    simp [force] at hit
  · intro h
    apply Nat.le_of_not_gt
    intro cheap
    have affordable := bit_budget d 4 (10-g.length) (by decide) (by omega)
    have force : (singles g b).testBit (index d) = true := by
      apply bit_all d _ (fun r => (covered g r).1 ^^^ (covered g r).2)
      intro r m
      have one := h r (by simpa using (List.mem_filter.mp m).2)
      have a := (bit_covered d r g).1.mpr (by omega)
      have c : (covered g r).2.testBit (index d) = false := by
        apply Bool.eq_false_iff.mpr
        rw [ne_eq,(bit_covered _ _ _).2,one]
        decide
      rw [Nat.testBit_xor,a,c]
      rfl
    simp [force,affordable] at hit

end TernaryColor.Packed
