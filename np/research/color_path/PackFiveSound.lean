import PackFive
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192

namespace TernaryColor.Packed

namespace Five

abbrev Digits := Nat → Fin 6
def address (ds : Digits) :=
  (ds 0).val + 6*(ds 1).val + 36*(ds 2).val + 216*(ds 3).val + 1296*(ds 4).val

theorem address_lt (ds : Digits) : address ds < 6^5 := by
  unfold address
  omega

set_option exponentiation.threshold 8000 in
theorem all_bits (ds : Digits) : (ones (6^5)).testBit (address ds) = true := by
  rw [ones_pow,Nat.testBit_two_pow_sub_one]
  exact decide_eq_true (address_lt ds)

theorem port_bit (ds : Digits) (r : Row) (i : Nat) (lt : i < 5) (c : Color) :
    (look r i c).testBit (address ds) = (base r (ds i).val != c) := by
  have lookup : look r i c = join r i c := by
    rcases (by decide : ∀ a : Color, a=0 ∨ a=1 ∨ a=2) c with rfl|rfl|rfl <;> rfl
  let j : Fin (List.range 6).length := ⟨(ds i).val,by simp⟩
  have width : 6^i * (List.range 6).length ∣ 6^5 := by
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> decide
  have atI : (address ds / 6^i) % (List.range 6).length = j.val := by
    change (address ds / 6^i) % 6 = (ds i).val
    unfold address
    rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 by omega) with rfl|rfl|rfl|rfl|rfl <;> omega
  rw [lookup,join,test_stripe _ j (address_lt ds) (Nat.pow_pos (by decide)) width atI]
  simp [j]

def permittedAt (xs : List Nat) (ds : Digits) (r : Row) (f : Word) (i : Nat) : Bool :=
  match xs[i]? with
  | none => true
  | some v => base r (ds i).val != f v

def fitsAt (xs : List Nat) (ds : Digits) (r : Row) (f : Word) :=
  (List.range 5).all (permittedAt xs ds r f)

theorem pass_bit (xs : List Nat) (ds : Digits) (r : Row) (f : Word) (i : Nat) (lt : i < 5) :
    (pass r f xs i).testBit (address ds) = permittedAt xs ds r f i := by
  unfold pass permittedAt
  cases xs[i]?
  · exact all_bits ds
  · exact port_bit ds r i lt _

theorem mask_bit (xs : List Nat) (ds : Digits) (r : Row) (f : Word) :
    (mask xs r f).testBit (address ds) = fitsAt xs ds r f := by
  simp only [mask,Nat.testBit_and,pass_bit xs ds r f 0 (by decide),pass_bit xs ds r f 1 (by decide),
    pass_bit xs ds r f 2 (by decide),pass_bit xs ds r f 3 (by decide),pass_bit xs ds r f 4 (by decide)]
  unfold fitsAt
  rw [show List.range 5 = [0,1,2,3,4] by rfl]
  simp [Bool.and_assoc]

theorem roll_bit (xs : List Nat) (ds : Digits) (r : Row) (ws : List Word) :
    let n := ws.countP (fitsAt xs ds r)
    let z := roll xs r ws
    (z.1.testBit (address ds) = true ↔ 0 < n) ∧
    (z.2.1.testBit (address ds) = true ↔ 1 < n) ∧
    (z.2.2.testBit (address ds) = true ↔ 2 < n) := by
  unfold roll
  induction ws with
  | nil => simp
  | cons a ws ih =>
    simp only [List.foldr_cons,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,
      ih.1,ih.2.1,ih.2.2,mask_bit,List.countP_cons]
    cases h : fitsAt xs ds r a <;> simp only [Bool.false_eq_true,or_false,false_or,and_false,
      ite_false,ite_true,and_true,or_true,true_iff,Nat.add_zero,iff_self,true_and] <;> omega

theorem all_rows (ds : Digits) (rs : List Row) (m : Row → Nat)
    (yes : ∀ r ∈ rs, (m r).testBit (address ds) = true) :
    (rs.foldr (fun r z => m r &&& z) (ones (6^5))).testBit (address ds) = true := by
  induction rs with
  | nil => exact all_bits ds
  | cons a rs ih =>
    rw [List.foldr_cons,Nat.testBit_and,yes a (by simp),ih (fun r h => yes r (List.mem_cons_of_mem _ h))]
    rfl

def fibers (xs : List Nat) (ds : Digits) (g : Graph) (r : Row) :=
  (inventory (slots 5) g reject).countP (fitsAt xs ds r)

theorem exclude (xs : List Nat) (ds : Digits) (g : Graph) (b : Row) (ok : noMatch xs g b = true)
    (no : fibers xs ds g b = 0) (yes : ∀ r, r≠b → 0 < fibers xs ds g r) :
    (∃ r, r≠b ∧ fibers xs ds g r < 3) ∧ (∃ r, r≠b ∧ 2 < fibers xs ds g r) := by
  have bit (r) : ((cap xs g r).1.testBit (address ds) = true ↔ 0 < fibers xs ds g r) ∧
      ((cap xs g r).2.2.testBit (address ds) = true ↔ 2 < fibers xs ds g r) :=
    ⟨(roll_bit xs ds r _).1,(roll_bit xs ds r _).2.2⟩
  have miss : (cap xs g b).1.testBit (address ds) = false := by
    apply Bool.eq_false_iff.mpr
    rw [ne_eq,(bit b).1,no]
    decide
  have hit := congrArg (fun z : Nat => z.testBit (address ds)) (eq_of_beq ok)
  simp only [Nat.testBit_and,miss,Bool.and_false] at hit
  apply And.intro
  · apply Classical.byContradiction
    intro all
    have force : (both xs g b).testBit (address ds) = true := by
      rw [both,Nat.testBit_or,Bool.or_eq_true]
      left
      apply all_rows ds _ (fun r => (cap xs g r).2.2)
      intro r m
      have neq : r ≠ b := by simpa using (List.mem_filter.mp m).2
      exact (bit r).2.mpr (Nat.le_of_not_gt (fun small => all ⟨r,neq,small⟩))
    simp [force] at hit
  · apply Classical.byContradiction
    intro all
    have force : (both xs g b).testBit (address ds) = true := by
      rw [both,Nat.testBit_or,Bool.or_eq_true]
      right
      apply all_rows ds _ (fun r => (cap xs g r).1 ^^^ (cap xs g r).2.2)
      intro r m
      have neq : r ≠ b := by simpa using (List.mem_filter.mp m).2
      have zero : (cap xs g r).2.2.testBit (address ds) = false :=
        Bool.eq_false_iff.mpr (fun x => all ⟨r,neq,(bit r).2.mp x⟩)
      rw [Nat.testBit_xor,(bit r).1.mpr (yes r neq),zero]
      rfl
    simp [force] at hit

end Five
end TernaryColor.Packed
