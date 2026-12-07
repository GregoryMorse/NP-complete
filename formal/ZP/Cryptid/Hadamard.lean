module

public import ZP.Cryptid.HadamardSeg
public import ZP.Cryptid.CertHadamard

@[expose] public section

/-!
# The Hadamard machine halts iff some order `4k` has no Hadamard matrix

`hadamardLogic` (`cryptids/hadamard.py`) keeps `T M N  M f v m .. v m  M f v m .. v m ..` on its
tape: a signed unary tally `T`, the order `n` in unary, and the `n` rows of a candidate matrix (a
flag `f`, then an entry `v` and a mark `m` per column). For each candidate (an `n²`-bit counter
from `0` up) it compares every pair of rows `i < j` column by column on the tally; the first pair
that is not orthogonal sends it to the next candidate, and a candidate passing them all to the
order `n + 4`. The counter overflows, the halt, only when no candidate passes. The segments are
`ZP/Cryptid/HadamardSeg.lean` (`formal/scripts/gen_hadamard.py`).
-/

namespace ZP.HD

open ZP.Cry

/-- List normal form. -/
theorem rep_add {α : Type} (m k : Nat) (x : α) :
    List.replicate (m + k) x = List.replicate m x ++ List.replicate k x :=
  List.replicate_append_replicate.symm

/-- List normal form. -/
macro "cnorm" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
  List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm,
  rep_add, Nat.zero_add, Nat.add_zero] at *)

/-! ## Encodings -/

/-- An entry: `true` is `1`, `false` is `0`. -/
def cv (b : Bool) : Nat := if b then 3 else 2

/-- The pairs `v m` of the entries `l`, every mark `m`. -/
def prs (l : List Bool) (m : Nat) : List Nat := l.flatMap fun b => [cv b, m]

/-- A row: flag `f`, the marked entries `D`, then the unmarked `E`. -/
def rowE (f : Nat) (D E : List Bool) : List Nat := 1 :: f :: (prs D 3 ++ prs E 2)

/-- Unflagged, unmarked rows. -/
def mat (rs : List (List Bool)) : List Nat := rs.flatMap (rowE 2 [])

/-- `mat A` from the first flag on: `mat A ++ 1 :: R = 1 :: (rl A ++ R)`. -/
def rl : List (List Bool) → List Nat
  | [] => []
  | a :: A => 2 :: (prs a 2 ++ 1 :: rl A)

/-- The zero row. -/
local notation "zr " k:max => List.replicate k false

@[simp] theorem prs_nil (m : Nat) : prs [] m = [] := rfl

@[simp] theorem prs_cons (b : Bool) (l : List Bool) (m : Nat) : prs (b :: l) m = cv b :: m :: prs l m := rfl

@[simp] theorem prs_append (l l' : List Bool) (m : Nat) : prs (l ++ l') m = prs l m ++ prs l' m := by
  simp [prs]

theorem prs_snoc (l : List Bool) (b : Bool) (m : Nat) : prs (l ++ [b]) m = prs l m ++ [cv b, m] := by
  simp

theorem prs_zr (k : Nat) : prs (zr k) 2 = List.replicate (2 * k) 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, List.replicate_succ, prs_cons, ih]
    simp [cv, List.replicate_succ]

theorem prs_zr3 (k : Nat) : prs (zr (k + 1)) 3 = prs (zr k) 3 ++ [2, 3] := by
  rw [List.replicate_succ', prs_snoc]; rfl

theorem cv_23 (b : Bool) : cv b = 2 ∨ cv b = 3 := by cases b <;> simp [cv]

theorem prs_w (l : List Bool) {m : Nat} (hm : m = 2 ∨ m = 3) : W23 (prs l m) := by
  induction l with
  | nil => exact W23.nil
  | cons b l ih => exact W23.cons (cv_23 b) (W23.cons hm ih)

theorem rowE_w (f : Nat) (hf : f = 2 ∨ f = 3) (D E : List Bool) : W123 (rowE f D E) :=
  W123.cons (Or.inl rfl) (W123.cons (by omega)
    (W23.w (W23.app (prs_w D (Or.inr rfl)) (prs_w E (Or.inl rfl)))))

theorem mat_w (rs : List (List Bool)) : W123 (mat rs) := by
  induction rs with
  | nil => exact W123.nil
  | cons r rs ih => exact W123.app (rowE_w 2 (Or.inl rfl) [] r) ih

@[simp] theorem mat_nil : mat [] = [] := rfl

@[simp] theorem mat_cons (r : List Bool) (rs : List (List Bool)) : mat (r :: rs) = rowE 2 [] r ++ mat rs := rfl

@[simp] theorem mat_append (A B : List (List Bool)) : mat (A ++ B) = mat A ++ mat B := by
  simp [mat]

theorem mat_rl (A : List (List Bool)) (R : List Nat) : mat A ++ 1 :: R = 1 :: (rl A ++ R) := by
  induction A with
  | nil => rfl
  | cons a A ih => simp [rowE, rl, ih]

@[simp] theorem rl_nil : rl [] = [] := rfl

theorem rl_cons (a : List Bool) (A : List (List Bool)) : rl (a :: A) = 2 :: (prs a 2 ++ 1 :: rl A) := rfl

theorem rl_snoc (A : List (List Bool)) (a : List Bool) : rl (A ++ [a]) = rl A ++ 2 :: (prs a 2 ++ [1]) := by
  induction A with
  | nil => rfl
  | cons b A ih => simp [rl, ih]

theorem rep_w23 (k a : Nat) (ha : a = 2 ∨ a = 3) : W23 (List.replicate k a) := by
  induction k with
  | zero => exact W23.nil
  | succ k ih => exact W23.cons ha ih

@[simp] theorem cv_t : cv true = 3 := rfl
@[simp] theorem cv_f : cv false = 2 := rfl

theorem prs_rep_comm (n m : Nat) (X : List Nat) :
    prs (List.replicate n false) m ++ 2 :: m :: X = 2 :: m :: (prs (List.replicate n false) m ++ X) := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, prs_cons, cv_f, List.cons_append, ih]

/-- List normal form, the encodings unfolded. -/
macro "hnorm" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
  List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm,
  rep_add, Nat.zero_add, Nat.add_zero, mat_cons, mat_nil, mat_append, rowE, prs_nil, prs_cons,
  prs_append, cv_t, cv_f, prs_rep_comm, prs_zr] at *)

/-! Word membership, for `simp`. -/

theorem mem0123 (a : Nat) : a ∈ S0123 ↔ a < 4 := by simp [S0123]; omega
theorem mem123 (a : Nat) : a ∈ S123 ↔ a = 1 ∨ a = 2 ∨ a = 3 := by simp [S123]
theorem mem23 (a : Nat) : a ∈ S23 ↔ a = 2 ∨ a = 3 := by simp [S23]

@[simp] theorem w0_nil : W0123 [] := W0123.nil
@[simp] theorem w0_app {u v : List Nat} : W0123 (u ++ v) ↔ W0123 u ∧ W0123 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
   fun h => W0123.app h.1 h.2⟩
@[simp] theorem w0_cons {a : Nat} {u : List Nat} : W0123 (a :: u) ↔ a < 4 ∧ W0123 u :=
  ⟨fun h => ⟨(mem0123 a).1 (h a List.mem_cons_self), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩,
   fun h => W0123.cons h.1 h.2⟩
@[simp] theorem w0_rep {k a : Nat} (ha : a < 4) : W0123 (List.replicate k a) := W0123.rep ha

@[simp] theorem w1_nil : W123 [] := W123.nil
@[simp] theorem w1_app {u v : List Nat} : W123 (u ++ v) ↔ W123 u ∧ W123 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
   fun h => W123.app h.1 h.2⟩
@[simp] theorem w1_cons {a : Nat} {u : List Nat} : W123 (a :: u) ↔ (a = 1 ∨ a = 2 ∨ a = 3) ∧ W123 u :=
  ⟨fun h => ⟨(mem123 a).1 (h a List.mem_cons_self), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩,
   fun h => W123.cons h.1 h.2⟩
@[simp] theorem w1_rep {k a : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) : W123 (List.replicate k a) := W123.rep ha

@[simp] theorem w2_nil : W23 [] := W23.nil
@[simp] theorem w2_app {u v : List Nat} : W23 (u ++ v) ↔ W23 u ∧ W23 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
   fun h => W23.app h.1 h.2⟩
@[simp] theorem w2_cons {a : Nat} {u : List Nat} : W23 (a :: u) ↔ (a = 2 ∨ a = 3) ∧ W23 u :=
  ⟨fun h => ⟨(mem23 a).1 (h a List.mem_cons_self), fun b hb => h b (List.mem_cons_of_mem _ hb)⟩,
   fun h => W23.cons h.1 h.2⟩
@[simp] theorem w2_rep {k a : Nat} (ha : a = 2 ∨ a = 3) : W23 (List.replicate k a) := rep_w23 k a ha

@[simp] theorem w2_prs (l : List Bool) {m : Nat} (hm : m = 2 ∨ m = 3) : W23 (prs l m) := prs_w l hm
@[simp] theorem w1_prs (l : List Bool) {m : Nat} (hm : m = 2 ∨ m = 3) : W123 (prs l m) := W23.w (prs_w l hm)
@[simp] theorem w0_prs (l : List Bool) {m : Nat} (hm : m = 2 ∨ m = 3) : W0123 (prs l m) :=
  W123.w0 (W23.w (prs_w l hm))
@[simp] theorem w1_mat (rs : List (List Bool)) : W123 (mat rs) := mat_w rs
@[simp] theorem w0_mat (rs : List (List Bool)) : W0123 (mat rs) := W123.w0 (mat_w rs)
@[simp] theorem w1_rl (A : List (List Bool)) : W123 (rl A) := by
  induction A with
  | nil => exact W123.nil
  | cons a A ih => simp [rl, ih]
@[simp] theorem w0_rl (A : List (List Bool)) : W0123 (rl A) := W123.w0 (w1_rl A)
@[simp] theorem w1_rowE (f : Nat) (hf : f = 2 ∨ f = 3) (D E : List Bool) : W123 (rowE f D E) := rowE_w f hf D E
@[simp] theorem w0_rowE (f : Nat) (hf : f = 2 ∨ f = 3) (D E : List Bool) : W0123 (rowE f D E) :=
  W123.w0 (rowE_w f hf D E)

/-! ## Building the zero matrix -/

theorem r1Loop : ∀ w u x, LL.Reach
    (hdR QHadamard.«R1t» [] (1 :: (List.replicate u 2 ++ List.replicate w 3 ++ 1 :: 2 :: List.replicate x 2)))
    (hdR QHadamard.«R1t» [] (1 :: (List.replicate (u + w) 2 ++ 1 :: 2 :: List.replicate (x + 2 * w) 2))) := by
  intro w
  induction w with
  | zero => intro u x; simpa using LTM.Reach.refl LL _
  | succ w ih =>
    intro u x
    have h1 := r1Step u w x
    have h2 := ih (u + 1) (x + 2)
    rw [show u + 1 + w = u + (w + 1) by omega, show x + 2 + 2 * w = x + 2 * (w + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- Row 1. -/
theorem row1 (n : Nat) : LL.Reach (hdR QHadamard.«BA» (1 :: List.replicate (n + 1) 3) [])
    (hdR QHadamard.«RWt» [] (1 :: (List.replicate 1 2 ++ List.replicate n 3 ++ mat [zr (n + 1)]))) := by
  have h1 := ba (n + 1)
  have h2 := r1Loop (n + 1) 0 0
  have h3 := r1End n (2 * (n + 1))
  simp only [mat_cons, mat_nil, rowE, prs_zr, prs_nil, List.nil_append, List.append_nil] at *
  cnorm
  exact h1.trans (h2.trans h3)

theorem cpSkips : ∀ c L R, W0123 L → W0123 R → LL.Reach (hdR QHadamard.«CPv» L (prs (zr c) 3 ++ R))
    (hdR QHadamard.«CPv» (L ++ prs (zr c) 3) R) := by
  intro c
  induction c with
  | zero => intro L R _ _; simpa using LTM.Reach.refl LL _
  | succ c ih =>
    intro L R hL hR
    have h1 := ih L (2 :: 3 :: R) hL (by simp [hR])
    have h2 := cpSkip (L ++ prs (zr c) 3) R (by simp [hL]) hR
    rw [prs_zr3]
    simp only [List.append_assoc, List.cons_append, List.nil_append] at *
    exact h1.trans h2

theorem unLoop (Q : List Nat) (hQ : W0123 Q) : ∀ c S, W0123 S → LL.Reach (hd QHadamard.«UNv» (Q ++ prs (zr c) 3 ++ [2]) S)
    (hd QHadamard.«UNv» (Q ++ [2]) (prs (zr c) 2 ++ S)) := by
  intro c
  induction c with
  | zero => intro S _; simpa using LTM.Reach.refl LL _
  | succ c ih =>
    intro S hS
    have h1 := unPair (Q ++ prs (zr c) 3) S (by simp [hQ]) hS
    have h2 := ih (2 :: 2 :: S) (by simp [hS])
    rw [prs_zr3]
    hnorm
    exact h1.trans h2

/-- The copy loop of a row: `c` pairs of row 1 copied (and marked). -/
def cpC (n u w c d : Nat) : ZC :=
  hdR QHadamard.«CPt» [] (1 :: (List.replicate u 2 ++ List.replicate w 3 ++ 1 :: 2 :: (prs (zr c) 3 ++
    prs (zr d) 2 ++ mat (List.replicate n (zr (c + d))) ++ 1 :: 2 :: prs (zr c) 2)))

theorem cpLoop (n u w : Nat) : ∀ d c, LL.Reach (cpC n u w c d) (cpC n u w (c + d) 0) := by
  intro d
  induction d with
  | zero => intro c; exact LTM.Reach.refl LL _
  | succ d ih =>
    intro c
    have h0 := cpHead (prs (zr c) 3 ++ prs (zr (d + 1)) 2 ++ mat (List.replicate n (zr (c + (d + 1)))) ++
      1 :: 2 :: prs (zr c) 2) u w (by simp)
    have h1 := cpSkips c (1 :: (List.replicate u 2 ++ List.replicate w 3 ++ [1, 2]))
      (prs (zr (d + 1)) 2 ++ mat (List.replicate n (zr (c + (d + 1)))) ++ 1 :: 2 :: prs (zr c) 2) (by simp) (by simp)
    have h2 := cpMark (List.replicate u 2 ++ List.replicate w 3 ++ 1 :: 2 :: prs (zr c) 3)
      (prs (zr d) 2 ++ mat (List.replicate n (zr (c + (d + 1)))) ++ 1 :: 2 :: prs (zr c) 2) (by simp) (by simp)
    have h3 := ih (c + 1)
    unfold cpC at *
    rw [show c + 1 + d = c + (d + 1) by omega] at h3
    rw [List.replicate_succ (n := d), prs_cons] at h0 h1
    rw [prs_zr3, List.replicate_succ' (n := c), prs_snoc] at h3
    simp only [cv] at *
    simp only [List.append_assoc, List.cons_append, List.nil_append, Bool.false_eq_true, ite_false] at *
    exact h0.trans (h1.trans (h2.trans h3))

theorem mat_rep_snoc (u : Nat) (r : List Bool) :
    mat (List.replicate u r) ++ 1 :: 2 :: prs r 2 = 1 :: 2 :: (prs r 2 ++ mat (List.replicate u r)) := by
  induction u with
  | zero => simp
  | succ u ih => simp only [List.replicate_succ, mat_cons, rowE, List.append_assoc, ih]; simp

/-- The row loop: `u + 1` rows built. -/
def rwC (n u w : Nat) : ZC :=
  hdR QHadamard.«RWt» [] (1 :: (List.replicate (u + 1) 2 ++ List.replicate w 3 ++
    mat (List.replicate (u + 1) (zr n))))

theorem rwOne (n u w : Nat) : LL.Reach (rwC (n + 1) u (w + 1)) (rwC (n + 1) (u + 1) w) := by
  have h1 := rwStep (prs (zr (n + 1)) 2 ++ mat (List.replicate u (zr (n + 1)))) (u + 1) w (by simp)
  have h2 := cpLoop u (u + 2) w (n + 1) 0
  have h3 := cpHead (prs (zr (n + 1)) 3 ++ mat (List.replicate u (zr (n + 1))) ++ 1 :: 2 :: prs (zr (n + 1)) 2)
    (u + 2) w (by simp)
  have h4 := cpSkips (n + 1) (1 :: (List.replicate (u + 2) 2 ++ List.replicate w 3 ++ [1, 2]))
    (mat (List.replicate u (zr (n + 1))) ++ 1 :: 2 :: prs (zr (n + 1)) 2) (by simp) (by simp)
  have h5 := cpEnd (1 :: (List.replicate (u + 2) 2 ++ List.replicate w 3 ++ [1, 2]) ++ prs (zr n) 3)
    (2 :: (prs (zr (n + 1)) 2 ++ mat (List.replicate u (zr (n + 1))))) (by simp) (by simp)
  have h6 := unLoop (1 :: (List.replicate (u + 2) 2 ++ List.replicate w 3 ++ [1, 2])) (by simp) n
    (2 :: 1 :: 2 :: (prs (zr (n + 1)) 2 ++ mat (List.replicate u (zr (n + 1))))) (by simp)
  have h7 := unEnd (List.replicate (u + 2) 2 ++ List.replicate w 3)
    (prs (zr n) 2 ++ 2 :: 1 :: 2 :: (prs (zr (n + 1)) 2 ++ mat (List.replicate u (zr (n + 1)))))
    (by simp) (by simp)
  unfold rwC cpC at *
  simp only [Nat.zero_add, Nat.add_zero] at h2
  simp only [List.append_assoc] at h2 h3 h4
  rw [mat_rep_snoc u (zr (n + 1))] at h2 h3 h4
  hnorm
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans h7)))))

theorem rwLoop (n : Nat) : ∀ w u, LL.Reach (rwC (n + 1) u w) (rwC (n + 1) (u + w) 0) := by
  intro w
  induction w with
  | zero => intro u; exact LTM.Reach.refl LL _
  | succ w ih =>
    intro u
    have h := ih (u + 1)
    rw [show u + 1 + w = u + (w + 1) by omega] at h
    exact (rwOne n u w).trans h

/-- Comparing rows `i` (after `A`) and `j` (after `Bm`), the tally empty, nothing marked. -/
def Kp (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj : List Bool)
    (C : List (List Bool)) : ZC :=
  hdR QHadamard.«CAt» [] (1 :: (List.replicate n 3 ++ mat A ++ rowE 3 [] ri ++ mat Bm ++ rowE 3 [] rj ++ mat C))

/-- The zero matrix of order `n + 2`, rows 1 and 2 compared. -/
theorem build (n : Nat) : LL.Reach (hdR QHadamard.«BA» (1 :: List.replicate (n + 2) 3) [])
    (Kp (n + 2) [] (zr (n + 2)) [] (zr (n + 2)) (List.replicate n (zr (n + 2)))) := by
  have h1 := row1 (n + 1)
  have h2 := rwLoop (n + 1) (n + 1) 0
  have h3 := rwEnd (2 :: (prs (zr (n + 2)) 2 ++ mat (List.replicate (n + 1) (zr (n + 2))))) (n + 2) (by simp)
  have h4 := sf (prs (zr (n + 2)) 2) (prs (zr (n + 2)) 2 ++ mat (List.replicate n (zr (n + 2)))) (n + 2)
    (by simp) (by simp)
  unfold rwC Kp at *
  hnorm
  exact h1.trans (h2.trans (h3.trans h4))

/-! ## Comparing two rows -/

/-- The signed unary tally: `t` units `1`, or `-t` units `0`. -/
def Tenc : Int → List Nat
  | Int.ofNat k => List.replicate k 3
  | Int.negSucc k => List.replicate (k + 1) 2

/-- One column's contribution to the dot product. -/
def sg (a b : Bool) : Int := if a = b then 1 else -1

@[simp] theorem sg_tt : sg true true = 1 := rfl
@[simp] theorem sg_ff : sg false false = 1 := rfl
@[simp] theorem sg_tf : sg true false = -1 := rfl
@[simp] theorem sg_ft : sg false true = -1 := rfl

theorem T_z1 : Tenc (Int.ofNat 0 + 1) = [3] := rfl
theorem T_zm : Tenc (Int.ofNat 0 + -1) = [2] := rfl
theorem T_p1 (k : Nat) : Tenc (Int.ofNat (k + 1) + 1) = 3 :: 3 :: List.replicate k 3 := rfl
theorem T_pm (k : Nat) : Tenc (Int.ofNat (k + 1) + -1) = List.replicate k 3 := by
  have : Int.ofNat (k + 1) + -1 = Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
  rw [this]; rfl
theorem T_n1 (k : Nat) : Tenc (Int.negSucc k + 1) = List.replicate k 2 := by cases k <;> rfl
theorem T_nm (k : Nat) : Tenc (Int.negSucc k + -1) = 2 :: 2 :: List.replicate k 2 := rfl
theorem T_z : Tenc (Int.ofNat 0) = [] := rfl
theorem T_z' : Tenc 0 = [] := rfl
theorem T_p (k : Nat) : Tenc (Int.ofNat (k + 1)) = 3 :: List.replicate k 3 := rfl
theorem T_n (k : Nat) : Tenc (Int.negSucc k) = 2 :: List.replicate k 2 := rfl

@[simp] theorem cv_lt (b : Bool) : cv b < 4 := by cases b <;> decide
@[simp] theorem cv_w1 (b : Bool) : cv b = 1 ∨ cv b = 2 ∨ cv b = 3 := by cases b <;> decide
@[simp] theorem cv_w2 (b : Bool) : cv b = 2 ∨ cv b = 3 := by cases b <;> decide

@[simp] theorem w0_Tenc (t : Int) : W0123 (Tenc t) := by cases t <;> simp [Tenc]

def qCBf (a : Bool) : Nat := if a then QHadamard.«CBf1» else QHadamard.«CBf0»
def qCBv (a : Bool) : Nat := if a then QHadamard.«CBv1» else QHadamard.«CBv0»

/-- Skipping unflagged rows, for a state that does it. -/
theorem skipRl (q : Nat) (hs : ∀ L X R, W0123 L → W23 X → W0123 R →
    LL.Reach (hdR q L (2 :: (X ++ 1 :: R))) (hdR q (L ++ 2 :: (X ++ [1])) R)) :
    ∀ A L R, W0123 L → W0123 R → LL.Reach (hdR q L (rl A ++ R)) (hdR q (L ++ rl A) R) := by
  intro A
  induction A with
  | nil => intro L R _ _; simpa using LTM.Reach.refl LL _
  | cons a A ih =>
    intro L R hL hR
    have h1 := hs L (prs a 2) (rl A ++ R) hL (by simp) (by simp [hR])
    have h2 := ih (L ++ 2 :: (prs a 2 ++ [1])) R (by simp [hL]) hR
    simp only [rl_cons, List.append_assoc, List.cons_append, List.nil_append] at *
    exact h1.trans h2

/-- Walking over pairs, each mark `m` turned into `m'`, for a state that does it. -/
theorem walkPrs (q m m' : Nat) (hm0 : m = 2 ∨ m = 3) (hs : ∀ b L R, W0123 L → W0123 R →
    LL.Reach (hdR q L (cv b :: m :: R)) (hdR q (L ++ [cv b, m']) R)) :
    ∀ D L R, W0123 L → W0123 R → (m' = 2 ∨ m' = 3) →
      LL.Reach (hdR q L (prs D m ++ R)) (hdR q (L ++ prs D m') R) := by
  intro D
  induction D with
  | nil => intro L R _ _ _; simpa using LTM.Reach.refl LL _
  | cons b D ih =>
    intro L R hL hR hm
    have h1 := hs b L (prs D m ++ R) hL (by simp [hR, hm0])
    have h2 := ih (L ++ [cv b, m']) R (by simp [hL]; omega) hR hm
    simp only [prs_cons, List.append_assoc, List.cons_append, List.nil_append] at *
    exact h1.trans h2

theorem caSkipB (b : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR QHadamard.«CAv» L (cv b :: 3 :: R)) (hdR QHadamard.«CAv» (L ++ [cv b, 3]) R) := by
  cases b
  · exact caSkip0 L R hL hR
  · exact caSkip1 L R hL hR

theorem caMarkB (a : Bool) (L X R : List Nat) (hL : W0123 L) (hX : W23 X) (hR : W0123 R) :
    LL.Reach (hdR QHadamard.«CAv» L (cv a :: 2 :: (X ++ 1 :: R)))
      (hdR (qCBf a) (L ++ cv a :: 3 :: (X ++ [1])) R) := by
  cases a
  · exact caMark0 L X R hL hX hR
  · exact caMark1 L X R hL hX hR

theorem skipCBfB (a : Bool) (L X R : List Nat) (hL : W0123 L) (hX : W23 X) (hR : W0123 R) :
    LL.Reach (hdR (qCBf a) L (2 :: (X ++ 1 :: R))) (hdR (qCBf a) (L ++ 2 :: (X ++ [1])) R) := by
  cases a
  · exact skipCBf0 L X R hL hX hR
  · exact skipCBf1 L X R hL hX hR

theorem cbFlagB (a : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR (qCBf a) L (3 :: R)) (hdR (qCBv a) (L ++ [3]) R) := by
  cases a
  · exact cbFlag0 L R hL hR
  · exact cbFlag1 L R hL hR

theorem cbSkipB (a b : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR (qCBv a) L (cv b :: 3 :: R)) (hdR (qCBv a) (L ++ [cv b, 3]) R) := by
  cases a <;> cases b
  · exact cbSkip00 L R hL hR
  · exact cbSkip01 L R hL hR
  · exact cbSkip10 L R hL hR
  · exact cbSkip11 L R hL hR

theorem cbMarkB (a b : Bool) (t : Int) (Z R : List Nat) (hZ : W123 Z) (hR : W0123 R) :
    LL.Reach (hdR (qCBv a) (Tenc t ++ 1 :: Z) (cv b :: 2 :: R))
      (hdR QHadamard.«CAt» (Tenc (t + sg a b)) (1 :: (Z ++ cv b :: 3 :: R))) := by
  rcases t with (_ | k) | k <;> cases a <;> cases b <;>
    simp only [sg_tt, sg_ff, sg_tf, sg_ft, T_z1, T_zm, T_p1, T_pm, T_n1, T_nm, T_z, T_p, T_n,
      List.nil_append, List.cons_append] <;>
    first
    | exact cbMark00z Z R hZ hR | exact cbMark01z Z R hZ hR | exact cbMark10z Z R hZ hR
    | exact cbMark11z Z R hZ hR
    | exact cbMark00p Z R k hZ hR | exact cbMark01p Z R k hZ hR | exact cbMark10p Z R k hZ hR
    | exact cbMark11p Z R k hZ hR
    | exact cbMark00n Z R k hZ hR | exact cbMark01n Z R k hZ hR | exact cbMark10n Z R k hZ hR
    | exact cbMark11n Z R k hZ hR

/-- Comparing rows `i` and `j`: the tally `t`, the marked entries `Di`, `Dj`. -/
def Kt (n : Nat) (t : Int) (A : List (List Bool)) (Di Ei : List Bool) (Bm : List (List Bool))
    (Dj Ej : List Bool) (C : List (List Bool)) : ZC :=
  hdR QHadamard.«CAt» (Tenc t) (1 :: (List.replicate n 3 ++ 1 :: (rl A ++ 3 :: (prs Di 3 ++ prs Ei 2 ++
    1 :: (rl Bm ++ 3 :: (prs Dj 3 ++ prs Ej 2 ++ mat C))))))

theorem colStep (n : Nat) (t : Int) (A : List (List Bool)) (Di : List Bool) (a : Bool) (Ei : List Bool)
    (Bm : List (List Bool)) (Dj : List Bool) (b : Bool) (Ej : List Bool) (C : List (List Bool)) :
    LL.Reach (Kt n t A Di (a :: Ei) Bm Dj (b :: Ej) C)
      (Kt n (t + sg a b) A (Di ++ [a]) Ei Bm (Dj ++ [b]) Ej C) := by
  have h1 := caHead (Tenc t) (rl A ++ 3 :: (prs Di 3 ++ prs (a :: Ei) 2 ++ 1 :: (rl Bm ++ 3 ::
    (prs Dj 3 ++ prs (b :: Ej) 2 ++ mat C)))) n (by simp) (by simp)
  have h2 := skipRl QHadamard.«CAf» skipCAf A (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]))
    (3 :: (prs Di 3 ++ prs (a :: Ei) 2 ++ 1 :: (rl Bm ++ 3 :: (prs Dj 3 ++ prs (b :: Ej) 2 ++ mat C))))
    (by simp) (by simp)
  have h3 := caFlag (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]) ++ rl A)
    (prs Di 3 ++ prs (a :: Ei) 2 ++ 1 :: (rl Bm ++ 3 :: (prs Dj 3 ++ prs (b :: Ej) 2 ++ mat C)))
    (by simp) (by simp)
  have h4 := walkPrs QHadamard.«CAv» 3 3 (Or.inr rfl) caSkipB Di
    (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3])
    (prs (a :: Ei) 2 ++ 1 :: (rl Bm ++ 3 :: (prs Dj 3 ++ prs (b :: Ej) 2 ++ mat C))) (by simp) (by simp)
    (Or.inr rfl)
  have h5 := caMarkB a (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ prs Di 3) (prs Ei 2)
    (rl Bm ++ 3 :: (prs Dj 3 ++ prs (b :: Ej) 2 ++ mat C)) (by simp) (by simp) (by simp)
  have h6 := skipRl (qCBf a) (skipCBfB a) Bm
    (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ prs Di 3 ++ cv a :: 3 :: (prs Ei 2 ++ [1]))
    (3 :: (prs Dj 3 ++ prs (b :: Ej) 2 ++ mat C)) (by simp) (by simp)
  have h7 := cbFlagB a
    (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ prs Di 3 ++ cv a :: 3 :: (prs Ei 2 ++ [1]) ++ rl Bm)
    (prs Dj 3 ++ prs (b :: Ej) 2 ++ mat C) (by simp) (by simp)
  have h8 := walkPrs (qCBv a) 3 3 (Or.inr rfl) (cbSkipB a) Dj
    (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ prs Di 3 ++ cv a :: 3 :: (prs Ei 2 ++ [1]) ++
      rl Bm ++ [3]) (prs (b :: Ej) 2 ++ mat C) (by simp) (by simp) (Or.inr rfl)
  have h9 := cbMarkB a b t (List.replicate n 3 ++ 1 :: (rl A ++ 3 :: (prs Di 3 ++ cv a :: 3 :: (prs Ei 2 ++
    1 :: (rl Bm ++ 3 :: prs Dj 3))))) (prs Ej 2 ++ mat C) (by simp) (by simp)
  unfold Kt
  simp only [prs_cons, prs_append, prs_nil, List.append_assoc, List.cons_append, List.nil_append] at *
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))))

theorem colLoop (n : Nat) (A Bm C : List (List Bool)) : ∀ Ei Ej, Ei.length = Ej.length → ∀ t Di Dj,
    LL.Reach (Kt n t A Di Ei Bm Dj Ej C) (Kt n (t + ZC.agree Ei Ej) A (Di ++ Ei) [] Bm (Dj ++ Ej) [] C) := by
  intro Ei
  induction Ei with
  | nil =>
    intro Ej h t Di Dj
    cases Ej with
    | nil => simpa [ZC.agree] using LTM.Reach.refl LL _
    | cons => simp at h
  | cons a Ei ih =>
    intro Ej h t Di Dj
    cases Ej with
    | nil => simp at h
    | cons b Ej =>
      have h1 := colStep n t A Di a Ei Bm Dj b Ej C
      have h2 := ih Ej (by simpa using h) (t + sg a b) (Di ++ [a]) (Dj ++ [b])
      have e1 : t + sg a b + ZC.agree Ei Ej = t + ZC.agree (a :: Ei) (b :: Ej) := by
        rw [Int.add_assoc]; rfl
      rw [e1] at h2
      simp only [List.append_assoc, List.singleton_append] at h2
      exact h1.trans h2

/-- Every column compared: on to the check of the tally. -/
theorem pairChk (n : Nat) (t : Int) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool))
    (rj : List Bool) (C : List (List Bool)) :
    LL.Reach (Kt n t A ri [] Bm rj [] C) (hdR QHadamard.«CAv»
      (Tenc t ++ 1 :: (List.replicate n 3 ++ 1 :: (rl A ++ 3 :: prs ri 3)))
      (1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))) := by
  have h1 := caHead (Tenc t) (rl A ++ 3 :: (prs ri 3 ++ 1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))) n
    (by simp) (by simp)
  have h2 := skipRl QHadamard.«CAf» skipCAf A (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]))
    (3 :: (prs ri 3 ++ 1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))) (by simp) (by simp)
  have h3 := caFlag (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]) ++ rl A)
    (prs ri 3 ++ 1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C))) (by simp) (by simp)
  have h4 := walkPrs QHadamard.«CAv» 3 3 (Or.inr rfl) caSkipB ri
    (Tenc t ++ 1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3])
    (1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C))) (by simp) (by simp) (Or.inr rfl)
  unfold Kt
  simp only [prs_nil, List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at *
  exact h1.trans (h2.trans (h3.trans h4))

/-- A pass over unflagged rows: flag, pairs (marks to `0`), the next row. -/
theorem procRl (qf qv : Nat)
    (hf : ∀ L R, W0123 L → W0123 R → LL.Reach (hdR qf L (2 :: R)) (hdR qv (L ++ [2]) R))
    (hp : ∀ b L R, W0123 L → W0123 R → LL.Reach (hdR qv L (cv b :: 2 :: R)) (hdR qv (L ++ [cv b, 2]) R))
    (hn : ∀ L R, W0123 L → W0123 R → LL.Reach (hdR qv L (1 :: R)) (hdR qf (L ++ [1]) R)) :
    ∀ A L R, W0123 L → W0123 R → LL.Reach (hdR qf L (rl A ++ R)) (hdR qf (L ++ rl A) R) := by
  intro A
  induction A with
  | nil => intro L R _ _; simpa using LTM.Reach.refl LL _
  | cons a A ih =>
    intro L R hL hR
    have h1 := hf L (prs a 2 ++ 1 :: (rl A ++ R)) hL (by simp [hR])
    have h2 := walkPrs qv 2 2 (Or.inl rfl) hp a (L ++ [2]) (1 :: (rl A ++ R)) (by simp [hL]) (by simp [hR])
      (Or.inl rfl)
    have h3 := hn (L ++ [2] ++ prs a 2) (rl A ++ R) (by simp [hL]) (by simp [hR])
    have h4 := ih (L ++ [2] ++ prs a 2 ++ [1]) R (by simp [hL]) hR
    simp only [rl_cons, List.append_assoc, List.cons_append, List.nil_append] at *
    exact h1.trans (h2.trans (h3.trans h4))

theorem procMat (qf qv : Nat)
    (hf : ∀ L R, W0123 L → W0123 R → LL.Reach (hdR qf L (2 :: R)) (hdR qv (L ++ [2]) R))
    (hp : ∀ b L R, W0123 L → W0123 R → LL.Reach (hdR qv L (cv b :: 2 :: R)) (hdR qv (L ++ [cv b, 2]) R))
    (hn : ∀ L R, W0123 L → W0123 R → LL.Reach (hdR qv L (1 :: R)) (hdR qf (L ++ [1]) R)) :
    ∀ C L R, W0123 L → W0123 R → LL.Reach (hdR qv L (mat C ++ R)) (hdR qv (L ++ mat C) R) := by
  intro C
  induction C with
  | nil => intro L R _ _; simpa using LTM.Reach.refl LL _
  | cons c C ih =>
    intro L R hL hR
    have h1 := hn L (2 :: (prs c 2 ++ mat C ++ R)) hL (by simp [hR])
    have h2 := hf (L ++ [1]) (prs c 2 ++ mat C ++ R) (by simp [hL]) (by simp [hR])
    have h3 := walkPrs qv 2 2 (Or.inl rfl) hp c (L ++ [1] ++ [2]) (mat C ++ R) (by simp [hL]) (by simp [hR])
      (Or.inl rfl)
    have h4 := ih (L ++ [1] ++ [2] ++ prs c 2) R (by simp [hL]) hR
    simp only [mat_cons, rowE, prs_nil, List.append_assoc, List.cons_append, List.nil_append] at *
    exact h1.trans (h2.trans (h3.trans h4))

theorem umP2 (b : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR QHadamard.«UMv» L (cv b :: 2 :: R)) (hdR QHadamard.«UMv» (L ++ [cv b, 2]) R) := by
  cases b
  · exact umPair00 L R hL hR
  · exact umPair10 L R hL hR

theorem umP3 (b : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR QHadamard.«UMv» L (cv b :: 3 :: R)) (hdR QHadamard.«UMv» (L ++ [cv b, 2]) R) := by
  cases b
  · exact umPair01 L R hL hR
  · exact umPair11 L R hL hR

theorem clP2 (b : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR QHadamard.«CLv» L (cv b :: 2 :: R)) (hdR QHadamard.«CLv» (L ++ [cv b, 2]) R) := by
  cases b
  · exact clPair00 L R hL hR
  · exact clPair10 L R hL hR

theorem clP3 (b : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR QHadamard.«CLv» L (cv b :: 3 :: R)) (hdR QHadamard.«CLv» (L ++ [cv b, 2]) R) := by
  cases b
  · exact clPair01 L R hL hR
  · exact clPair11 L R hL hR

/-- The tape of a pair of rows `i < j`, flagged, unmarked. -/
def tapeK (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj : List Bool)
    (C : List (List Bool)) : List Nat :=
  1 :: (List.replicate n 3 ++ 1 :: (rl A ++ 3 :: (prs ri 2 ++ 1 :: (rl Bm ++ 3 :: (prs rj 2 ++ mat C)))))

theorem Kt_zero (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj : List Bool)
    (C : List (List Bool)) : Kt n 0 A [] ri Bm [] rj C = hdR QHadamard.«CAt» [] (tapeK n A ri Bm rj C) := by
  simp [Kt, tapeK, Tenc]

/-- The rows are orthogonal: the marks cleared, on to the next pair. -/
theorem umAll (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj : List Bool)
    (C : List (List Bool)) :
    LL.Reach (hdR QHadamard.«UMf» (1 :: (List.replicate n 3 ++ [1]))
      (rl A ++ 3 :: (prs ri 3 ++ 1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))))
      (hdR QHadamard.«ADt» [] (tapeK n A ri Bm rj C)) := by
  have h1 := procRl _ _ umFlag0 umP2 umNext A (1 :: (List.replicate n 3 ++ [1]))
    (3 :: (prs ri 3 ++ 1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))) (by simp) (by simp)
  have h2 := umFlag1 (1 :: (List.replicate n 3 ++ [1]) ++ rl A) (prs ri 3 ++ 1 :: (rl Bm ++ 3 ::
    (prs rj 3 ++ mat C))) (by simp) (by simp)
  have h3 := walkPrs _ 3 2 (Or.inr rfl) umP3 ri (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3])
    (1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C))) (by simp) (by simp) (Or.inl rfl)
  have h4 := umNext (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ prs ri 2)
    (rl Bm ++ 3 :: (prs rj 3 ++ mat C)) (by simp) (by simp)
  have h5 := procRl _ _ umFlag0 umP2 umNext Bm (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++
    prs ri 2 ++ [1]) (3 :: (prs rj 3 ++ mat C)) (by simp) (by simp)
  have h6 := umFlag1 (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ prs ri 2 ++ [1] ++ rl Bm)
    (prs rj 3 ++ mat C) (by simp) (by simp)
  have h7 := walkPrs _ 3 2 (Or.inr rfl) umP3 rj (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++
    prs ri 2 ++ [1] ++ rl Bm ++ [3]) (mat C) (by simp) (by simp) (Or.inl rfl)
  have h8 := procMat _ _ umFlag0 umP2 umNext C (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++
    prs ri 2 ++ [1] ++ rl Bm ++ [3] ++ prs rj 2) [] (by simp) (by simp)
  have h9 := umEnd (List.replicate n 3 ++ [1] ++ rl A ++ [3] ++ prs ri 2 ++ [1] ++ rl Bm ++ [3] ++
    prs rj 2 ++ mat C) (by simp)
  unfold tapeK
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at *
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans h9)))))))

/-- The rows are not orthogonal: every flag and mark cleared. -/
theorem clAll (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj : List Bool)
    (C : List (List Bool)) :
    LL.Reach (hdR QHadamard.«CLf» (1 :: (List.replicate n 3 ++ [1]))
      (rl A ++ 3 :: (prs ri 3 ++ 1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))))
      (hdR QHadamard.«CLv» (1 :: (List.replicate n 3 ++ mat (A ++ ri :: Bm ++ rj :: C))) []) := by
  have h1 := procRl _ _ clFlag0 clP2 clNext A (1 :: (List.replicate n 3 ++ [1]))
    (3 :: (prs ri 3 ++ 1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))) (by simp) (by simp)
  have h2 := clFlag1 (1 :: (List.replicate n 3 ++ [1]) ++ rl A) (prs ri 3 ++ 1 :: (rl Bm ++ 3 ::
    (prs rj 3 ++ mat C))) (by simp) (by simp)
  have h3 := walkPrs _ 3 2 (Or.inr rfl) clP3 ri (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2])
    (1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C))) (by simp) (by simp) (Or.inl rfl)
  have h4 := clNext (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++ prs ri 2)
    (rl Bm ++ 3 :: (prs rj 3 ++ mat C)) (by simp) (by simp)
  have h5 := procRl _ _ clFlag0 clP2 clNext Bm (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++
    prs ri 2 ++ [1]) (3 :: (prs rj 3 ++ mat C)) (by simp) (by simp)
  have h6 := clFlag1 (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++ prs ri 2 ++ [1] ++ rl Bm)
    (prs rj 3 ++ mat C) (by simp) (by simp)
  have h7 := walkPrs _ 3 2 (Or.inr rfl) clP3 rj (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++
    prs ri 2 ++ [1] ++ rl Bm ++ [2]) (mat C) (by simp) (by simp) (Or.inl rfl)
  have h8 := procMat _ _ clFlag0 clP2 clNext C (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++
    prs ri 2 ++ [1] ++ rl Bm ++ [2] ++ prs rj 2) [] (by simp) (by simp)
  have e : mat (A ++ ri :: Bm ++ rj :: C) = 1 :: (rl A ++ 2 :: (prs ri 2 ++ 1 :: (rl Bm ++ 2 ::
      (prs rj 2 ++ mat C)))) := by
    simp only [mat_append, mat_cons, rowE, prs_nil, List.nil_append, List.append_assoc, List.cons_append]
    rw [mat_rl, mat_rl]
  rw [e]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at *
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))

/-- Row `j` was not the last: the next row becomes `j`. -/
theorem advJ (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj c : List Bool)
    (C : List (List Bool)) :
    LL.Reach (hdR QHadamard.«ADt» [] (tapeK n A ri Bm rj (c :: C)))
      (hdR QHadamard.«CAt» [] (tapeK n A ri (Bm ++ [rj]) c C)) := by
  have h1 := adHead (rl A ++ 3 :: (prs ri 2 ++ 1 :: (rl Bm ++ 3 :: (prs rj 2 ++ mat (c :: C))))) n
    (by simp)
  have h2 := skipRl _ skipADf A (1 :: (List.replicate n 3 ++ [1]))
    (3 :: (prs ri 2 ++ 1 :: (rl Bm ++ 3 :: (prs rj 2 ++ mat (c :: C))))) (by simp) (by simp)
  have h3 := adI (1 :: (List.replicate n 3 ++ [1]) ++ rl A) (prs ri 2)
    (rl Bm ++ 3 :: (prs rj 2 ++ mat (c :: C))) (by simp) (by simp) (by simp)
  have h4 := skipRl _ skipADg Bm (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ 3 :: (prs ri 2 ++ [1]))
    (3 :: (prs rj 2 ++ mat (c :: C))) (by simp) (by simp)
  have h5 := adJ (List.replicate n 3 ++ [1] ++ rl A ++ 3 :: (prs ri 2 ++ [1]) ++ rl Bm) (prs rj 2)
    (prs c 2 ++ mat C) (by simp) (by simp) (by simp)
  unfold tapeK
  simp only [rl_snoc, mat_cons, rowE, prs_nil, List.append_assoc, List.cons_append, List.nil_append] at *
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- After row `i`'s comparisons: `AL3` at its flag, the rows after it `R` unflagged. -/
def ALd (n : Nat) (A : List (List Bool)) (ri : List Bool) (R : List (List Bool)) : ZC :=
  hdR QHadamard.«AL3» (1 :: (List.replicate n 3 ++ [1]) ++ rl A) (3 :: (prs ri 2 ++ mat R))

/-- Row `j` was the last. -/
theorem advLast (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj : List Bool) :
    LL.Reach (hdR QHadamard.«ADt» [] (tapeK n A ri Bm rj [])) (ALd n A ri (Bm ++ [rj])) := by
  have h1 := adHead (rl A ++ 3 :: (prs ri 2 ++ 1 :: (rl Bm ++ 3 :: prs rj 2))) n (by simp)
  have h2 := skipRl _ skipADf A (1 :: (List.replicate n 3 ++ [1]))
    (3 :: (prs ri 2 ++ 1 :: (rl Bm ++ 3 :: prs rj 2))) (by simp) (by simp)
  have h3 := adI (1 :: (List.replicate n 3 ++ [1]) ++ rl A) (prs ri 2)
    (rl Bm ++ 3 :: prs rj 2) (by simp) (by simp) (by simp)
  have h4 := skipRl _ skipADg Bm (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ 3 :: (prs ri 2 ++ [1]))
    (3 :: prs rj 2) (by simp) (by simp)
  have h5 := adJLast (rl A ++ 3 :: (prs ri 2 ++ [1]) ++ rl Bm) (prs rj 2) n (by simp) (by simp)
  have h6 := skipRl _ skipAL3 A (1 :: (List.replicate n 3 ++ [1]))
    (3 :: (prs ri 2 ++ 1 :: (rl Bm ++ 2 :: prs rj 2))) (by simp) (by simp)
  unfold tapeK ALd
  have e : mat (Bm ++ [rj]) = 1 :: (rl Bm ++ 2 :: prs rj 2) := by
    rw [mat_append, mat_cons, mat_nil, List.append_nil, rowE, prs_nil, List.nil_append, mat_rl]
  rw [e]
  simp only [mat_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append] at *
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- Row `i + 1` was not the last but one: rows `i + 1` and `i + 2` compared next. -/
theorem alNext (n : Nat) (A : List (List Bool)) (ri x y : List Bool) (R : List (List Bool)) :
    LL.Reach (ALd n A ri (x :: y :: R)) (hdR QHadamard.«CAt» [] (tapeK n (A ++ [ri]) x [] y R)) := by
  have h := alI (List.replicate n 3 ++ [1] ++ rl A) (prs ri 2) (prs x 2) (prs y 2 ++ mat R)
    (by simp) (by simp) (by simp) (by simp)
  unfold ALd tapeK
  simp only [rl_snoc, rl_nil, mat_cons, rowE, prs_nil, List.append_assoc, List.cons_append,
    List.nil_append] at *
  exact h

theorem suEndB (b : Bool) (W : List Nat) (n : Nat) (hW : W123 W) :
    LL.Reach (hdR QHadamard.«SU1» [] (1 :: (List.replicate n 3 ++ 1 :: 2 :: cv b :: 2 :: W)))
      (hdR QHadamard.«BA» (1 :: (List.replicate n 3 ++ [3, 3, 3, 3])) []) := by
  cases b
  · exact suEnd0 W n hW
  · exact suEnd1 W n hW

/-- Row `i + 1` was the last: every pair is orthogonal, on to the order `n + 4`. -/
theorem alDone (n : Nat) (A : List (List Bool)) (ri x : List Bool) (hA : ∀ a ∈ A, a ≠ []) (hri : ri ≠ []) :
    LL.Reach (ALd n A ri [x]) (hdR QHadamard.«BA» (1 :: List.replicate (n + 4) 3) []) := by
  have h1 := alILast (List.replicate n 3 ++ [1] ++ rl A) (prs ri 2) (prs x 2) (by simp) (by simp) (by simp)
  have e : ∃ b W, W123 W ∧ rl A ++ 2 :: (prs ri 2 ++ 1 :: 3 :: prs x 2) = 2 :: cv b :: 2 :: W := by
    cases A with
    | nil =>
      obtain ⟨b, r, rfl⟩ : ∃ b r, ri = b :: r := by cases ri with | nil => exact absurd rfl hri | cons b r => exact ⟨b, r, rfl⟩
      exact ⟨b, prs r 2 ++ 1 :: 3 :: prs x 2, by simp, by simp⟩
    | cons a A =>
      obtain ⟨b, r, rfl⟩ : ∃ b r, a = b :: r := by
        cases a with | nil => exact absurd rfl (hA [] (by simp)) | cons b r => exact ⟨b, r, rfl⟩
      exact ⟨b, prs r 2 ++ 1 :: (rl A ++ 2 :: (prs ri 2 ++ 1 :: 3 :: prs x 2)), by simp,
        by simp [rl_cons]⟩
  obtain ⟨b, W, hW, e⟩ := e
  have h2 := suEndB b W n hW
  unfold ALd
  rw [show n + 4 = n + 1 + 1 + 1 + 1 from rfl, List.replicate_succ', List.replicate_succ',
    List.replicate_succ', List.replicate_succ']
  simp only [mat_cons, mat_nil, rowE, prs_nil, List.append_nil, List.nil_append, List.append_assoc,
    List.cons_append] at *
  rw [e] at h1
  exact h1.trans h2

theorem chkFailB (t : Int) (ht : t ≠ 0) (Z R : List Nat) (n : Nat) (hZ : W123 Z) (hR : W0123 R) :
    LL.Reach (hdR QHadamard.«CAv» (Tenc t ++ 1 :: (List.replicate n 3 ++ 1 :: Z)) (1 :: R))
      (hdR QHadamard.«CLf» (1 :: (List.replicate n 3 ++ [1])) (Z ++ 1 :: R)) := by
  rcases t with (_ | k) | k
  · exact absurd rfl ht
  · simp only [T_p, List.cons_append]
    exact chkFailp Z R n k hZ hR
  · simp only [T_n, List.cons_append]
    exact chkFailn Z R n k hZ hR

/-- The tape at the increment: the head on the last entry of the cleared rows. -/
def FailC (n : Nat) (rs : List (List Bool)) : ZC :=
  hd QHadamard.«INCv» (1 :: (List.replicate n 3 ++ (mat rs).dropLast)) [2]

theorem clEndAll (L : List Nat) (hL : W0123 L) (rs : List (List Bool)) (h : rs ≠ [])
    (hr : ∀ r ∈ rs, r ≠ []) :
    LL.Reach (hdR QHadamard.«CLv» (L ++ mat rs) []) (hd QHadamard.«INCv» (L ++ (mat rs).dropLast) [2]) := by
  rcases rs.eq_nil_or_concat with rfl | ⟨rs0, r, rfl⟩
  · exact absurd rfl h
  simp only [List.concat_eq_append] at *
  rcases r.eq_nil_or_concat with rfl | ⟨r0, b, rfl⟩
  · exact absurd rfl (hr [] (by simp))
  simp only [List.concat_eq_append] at *
  have e : mat (rs0 ++ [r0 ++ [b]]) = (mat rs0 ++ 1 :: 2 :: prs r0 2 ++ [cv b]) ++ [2] := by
    simp [rowE]
  rw [e, List.dropLast_concat]
  have h1 : LL.Reach (hdR QHadamard.«CLv» ((L ++ mat rs0 ++ 1 :: 2 :: prs r0 2) ++ [cv b, 2]) [])
      (hd QHadamard.«INCv» ((L ++ mat rs0 ++ 1 :: 2 :: prs r0 2) ++ [cv b]) [2]) := by
    cases b
    · exact clEnd0 _ (by simp [hL])
    · exact clEnd1 _ (by simp [hL])
  simp only [List.append_assoc, List.cons_append, List.nil_append] at *
  exact h1

theorem pairRun (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj : List Bool)
    (C : List (List Bool)) (h : ri.length = rj.length) :
    LL.Reach (hdR QHadamard.«CAt» [] (tapeK n A ri Bm rj C)) (hdR QHadamard.«CAv»
      (Tenc (ZC.agree ri rj) ++ 1 :: (List.replicate n 3 ++ 1 :: (rl A ++ 3 :: prs ri 3)))
      (1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))) := by
  have h1 := colLoop n A Bm C ri rj h 0 [] []
  have h2 := pairChk n (0 + ZC.agree ri rj) A ri Bm rj C
  rw [Kt_zero] at h1
  simp only [List.nil_append, Int.zero_add] at *
  exact h1.trans h2

theorem pairOk (n : Nat) (A : List (List Bool)) (ri : List Bool) (Bm : List (List Bool)) (rj : List Bool)
    (C : List (List Bool)) :
    LL.Reach (hdR QHadamard.«CAv» (Tenc 0 ++ 1 :: (List.replicate n 3 ++ 1 :: (rl A ++ 3 :: prs ri 3)))
      (1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))) (hdR QHadamard.«ADt» [] (tapeK n A ri Bm rj C)) := by
  have h1 := chkOk (rl A ++ 3 :: prs ri 3) (rl Bm ++ 3 :: (prs rj 3 ++ mat C)) n (by simp) (by simp)
  have h2 := umAll n A ri Bm rj C
  simp only [T_z', List.nil_append, List.append_assoc, List.cons_append] at *
  exact h1.trans h2

theorem pairFail (n : Nat) (t : Int) (ht : t ≠ 0) (A : List (List Bool)) (ri : List Bool)
    (Bm : List (List Bool)) (rj : List Bool) (C : List (List Bool)) (hr : ∀ r ∈ A ++ ri :: Bm ++ rj :: C, r ≠ []) :
    LL.Reach (hdR QHadamard.«CAv» (Tenc t ++ 1 :: (List.replicate n 3 ++ 1 :: (rl A ++ 3 :: prs ri 3)))
      (1 :: (rl Bm ++ 3 :: (prs rj 3 ++ mat C)))) (FailC n (A ++ ri :: Bm ++ rj :: C)) := by
  have h1 := chkFailB t ht (rl A ++ 3 :: prs ri 3) (rl Bm ++ 3 :: (prs rj 3 ++ mat C)) n (by simp) (by simp)
  have h2 := clAll n A ri Bm rj C
  have h3 := clEndAll (1 :: List.replicate n 3) (by simp) (A ++ ri :: Bm ++ rj :: C) (by simp) hr
  simp only [List.append_assoc, List.cons_append, List.nil_append] at *
  exact h1.trans (h2.trans h3)

/-- Row `i` against the rows `j` from `rj` on. -/
theorem inner (n : Nat) (A : List (List Bool)) (ri : List Bool) (hA : ∀ r ∈ A, r ≠ []) (hri : ri.length = n)
    (hn : 1 ≤ n) :
    ∀ C Bm rj, (∀ r ∈ Bm, r ≠ []) → rj.length = n → (∀ r ∈ C, r.length = n) →
      ((∀ r ∈ rj :: C, ZC.agree ri r = 0) →
        LL.Reach (hdR QHadamard.«CAt» [] (tapeK n A ri Bm rj C)) (ALd n A ri (Bm ++ rj :: C))) ∧
      ((∃ r ∈ rj :: C, ZC.agree ri r ≠ 0) →
        LL.Reach (hdR QHadamard.«CAt» [] (tapeK n A ri Bm rj C)) (FailC n (A ++ ri :: Bm ++ rj :: C))) := by
  have ne : ∀ r : List Bool, r.length = n → r ≠ [] := fun r h e => by subst e; simp at h; omega
  intro C
  induction C with
  | nil =>
    intro Bm rj hBm hrj _
    have h1 := pairRun n A ri Bm rj [] (by omega)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h0 : ZC.agree ri rj = 0 := h rj (by simp)
      rw [h0] at h1
      exact h1.trans ((pairOk n A ri Bm rj []).trans (advLast n A ri Bm rj))
    · obtain ⟨r, hr, h0⟩ := h
      simp only [List.mem_singleton] at hr
      subst hr
      refine h1.trans (pairFail n _ h0 A ri Bm r [] ?_)
      intro x hx
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil] at hx
      rcases hx with ((hx | hx | hx) | hx | hx) <;> first | exact hA x hx | exact hBm x hx | (subst hx; exact ne _ (by assumption)) | simp_all
  | cons c C ih =>
    intro Bm rj hBm hrj hC
    have h1 := pairRun n A ri Bm rj (c :: C) (by omega)
    by_cases h0 : ZC.agree ri rj = 0
    · rw [h0] at h1
      have h2 := (pairOk n A ri Bm rj (c :: C)).trans (advJ n A ri Bm rj c C)
      have hBm' : ∀ r ∈ Bm ++ [rj], r ≠ [] := by
        intro r hr
        simp only [List.mem_append, List.mem_singleton] at hr
        rcases hr with hr | rfl
        · exact hBm r hr
        · exact ne _ hrj
      obtain ⟨ih1, ih2⟩ := ih (Bm ++ [rj]) c hBm' (hC c (by simp)) (fun r hr => hC r (by simp [hr]))
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have := ih1 fun r hr => h r (by simp_all)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at this
        exact h1.trans (h2.trans this)
      · have := ih2 (by
          obtain ⟨r, hr, h3⟩ := h
          simp only [List.mem_cons] at hr
          rcases hr with rfl | hr
          · exact absurd h0 h3
          · exact ⟨r, List.mem_cons.2 hr, h3⟩)
        simp only [List.append_assoc, List.cons_append, List.nil_append] at this ⊢
        exact h1.trans (h2.trans this)
    · refine ⟨fun h => absurd (h rj (by simp)) h0, fun _ => ?_⟩
      refine h1.trans (pairFail n _ h0 A ri Bm rj (c :: C) ?_)
      intro x hx
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with ((hx | hx | hx) | hx | hx | hx)
      · exact hA x hx
      · subst hx; exact ne _ hri
      · exact hBm x hx
      · subst hx; exact ne _ hrj
      · subst hx; exact ne _ (hC _ (by simp))
      · exact ne _ (hC x (by simp [hx]))

/-- Rows `i, i + 1, …` (`ri`, `x`, `R`): every pair among them compared. -/
theorem outer (n : Nat) (hn : 1 ≤ n) : ∀ R A ri x, (∀ r ∈ A, r ≠ []) → ri.length = n → x.length = n →
    (∀ r ∈ R, r.length = n) →
    (List.Pairwise (fun r s => ZC.agree r s = 0) (ri :: x :: R) →
      LL.Reach (hdR QHadamard.«CAt» [] (tapeK n A ri [] x R))
        (hdR QHadamard.«BA» (1 :: List.replicate (n + 4) 3) [])) ∧
    (¬ List.Pairwise (fun r s => ZC.agree r s = 0) (ri :: x :: R) →
      LL.Reach (hdR QHadamard.«CAt» [] (tapeK n A ri [] x R)) (FailC n (A ++ ri :: x :: R))) := by
  have ne : ∀ r : List Bool, r.length = n → r ≠ [] := fun r h e => by subst e; simp at h; omega
  intro R
  induction R with
  | nil =>
    intro A ri x hA hri hx _
    obtain ⟨i1, i2⟩ := inner n A ri hA hri hn [] [] x (by simp) hx (by simp)
    refine ⟨fun h => ?_, fun h => ?_⟩
    · exact (i1 (by simpa using h)).trans (alDone n A ri x hA (ne _ hri))
    · simpa using i2 (by simpa using h)
  | cons y R ih =>
    intro A ri x hA hri hx hR
    obtain ⟨i1, i2⟩ := inner n A ri hA hri hn (y :: R) [] x (by simp) hx hR
    have hA' : ∀ r ∈ A ++ [ri], r ≠ [] := by
      intro r hr
      simp only [List.mem_append, List.mem_singleton] at hr
      rcases hr with hr | rfl
      · exact hA r hr
      · exact ne _ hri
    obtain ⟨o1, o2⟩ := ih (A ++ [ri]) x y hA' hx (hR y (by simp)) (fun r hr => hR r (by simp [hr]))
    have h2 := alNext n A ri x y R
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [List.pairwise_cons] at h
      exact (i1 h.1).trans (h2.trans (o1 h.2))
    · by_cases hall : ∀ r ∈ x :: y :: R, ZC.agree ri r = 0
      · have hnp : ¬ List.Pairwise (fun r s => ZC.agree r s = 0) (x :: y :: R) :=
          fun hp => h (List.pairwise_cons.2 ⟨hall, hp⟩)
        have h3 := o2 hnp
        simp only [List.append_assoc, List.singleton_append] at h3
        exact (i1 hall).trans (h2.trans h3)
      · have : ∃ r ∈ x :: y :: R, ZC.agree ri r ≠ 0 :=
          Classical.byContradiction fun hc =>
            hall fun r hr => Classical.byContradiction fun h' => hc ⟨r, hr, h'⟩
        simpa using i2 this

/-! ## The next candidate -/

/-- Entries with their preceding mark (or flag): `M f v m .. v m = 1 :: pv r ++ [2]`. -/
def pv (r : List Bool) : List Nat := r.flatMap fun b => [2, cv b]

@[simp] theorem pv_nil : pv [] = [] := rfl
@[simp] theorem pv_cons (b : Bool) (r : List Bool) : pv (b :: r) = 2 :: cv b :: pv r := rfl
@[simp] theorem pv_append (r r' : List Bool) : pv (r ++ r') = pv r ++ pv r' := by simp [pv]

theorem prs_pv (r : List Bool) : 2 :: prs r 2 = pv r ++ [2] := by
  induction r with
  | nil => rfl
  | cons b r ih => simp [ih]

@[simp] theorem w1_pv (r : List Bool) : W123 (pv r) := by
  induction r with
  | nil => exact W123.nil
  | cons b r ih => simp [ih]

@[simp] theorem w0_pv (r : List Bool) : W0123 (pv r) := W123.w0 (w1_pv r)

theorem dropLast_mat (rs : List (List Bool)) (r : List Bool) :
    (mat (rs ++ [r])).dropLast = mat rs ++ 1 :: pv r := by
  rw [mat_append, mat_cons, mat_nil, List.append_nil, rowE, prs_nil, List.nil_append, prs_pv,
    show mat rs ++ 1 :: (pv r ++ [2]) = (mat rs ++ 1 :: pv r) ++ [2] by simp, List.dropLast_concat]

/-- Binary increment, the most significant entry first. -/
def bumpR : List Bool → List Bool
  | [] => []
  | true :: t => false :: bumpR t
  | false :: t => true :: t

def bump (l : List Bool) : List Bool := (bumpR l.reverse).reverse

theorem bumpR_rep (k : Nat) (P : List Bool) :
    bumpR (List.replicate k true ++ false :: P) = List.replicate k false ++ true :: P := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bumpR, ih]

theorem bump_split (P : List Bool) (k : Nat) :
    bump (P ++ false :: List.replicate k true) = P ++ true :: List.replicate k false := by
  unfold bump
  simp [List.reverse_append, List.reverse_replicate, bumpR_rep]

theorem all_true (l : List Bool) (h : false ∉ l) : l = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp at h
    · simp at h; simp [List.replicate_succ, ← ih h]

theorem split_false : ∀ l : List Bool, false ∈ l → ∃ P k, l = P ++ false :: List.replicate k true := by
  intro l
  induction l with
  | nil => simp
  | cons b l ih =>
    intro h
    by_cases h' : false ∈ l
    · obtain ⟨P, k, e⟩ := ih h'
      exact ⟨b :: P, k, by rw [e]; rfl⟩
    · have hb : b = false := by cases b <;> simp_all
      exact ⟨[], l.length, by rw [hb, ← all_true l h']; rfl⟩

theorem bump_suffix (l : List Bool) (h : false ∈ l) (m : Nat) :
    bump (l ++ List.replicate m true) = bump l ++ List.replicate m false := by
  obtain ⟨P, k, rfl⟩ := split_false l h
  rw [List.append_assoc, List.cons_append, ← rep_add, bump_split, bump_split, rep_add]
  simp

theorem incTB (b : Bool) (X R : List Nat) (hX : W0123 X) (hR : W0123 R) :
    LL.Reach (hd QHadamard.«INCv» (X ++ [cv b, 2, 3]) R) (hd QHadamard.«INCv» (X ++ [cv b]) (2 :: 2 :: R)) := by
  cases b
  · exact incT0 X R hX hR
  · exact incT1 X R hX hR

theorem crossB (b : Bool) (X R : List Nat) (hX : W0123 X) (hR : W0123 R) :
    LL.Reach (hd QHadamard.«INCv» (X ++ [cv b, 2, 1, 2, 3]) R)
      (hd QHadamard.«INCv» (X ++ [cv b]) (2 :: 1 :: 2 :: 2 :: R)) := by
  cases b
  · exact cross0 X R hX hR
  · exact cross1 X R hX hR

/-- The increment inside the last row with a `0`. -/
theorem incRow (Z : List Nat) (hZ : W123 Z) (P : List Bool) : ∀ k R, W0123 R →
    LL.Reach (hd QHadamard.«INCv» (1 :: (Z ++ 1 :: pv (P ++ false :: List.replicate k true))) (2 :: R))
      (hdR QHadamard.«SF1» [1] (Z ++ 1 :: (pv (P ++ true :: List.replicate k false) ++ 2 :: R))) := by
  intro k
  induction k with
  | zero =>
    intro R hR
    have h := incF (Z ++ 1 :: pv P) (2 :: R) (by simp [hZ]) (by simp [hR])
    simp only [pv_append, pv_cons, pv_nil, cv_t, cv_f, List.replicate_zero, List.append_assoc,
      List.cons_append, List.nil_append] at *
    exact h
  | succ k ih =>
    intro R hR
    obtain ⟨Q, b, e⟩ : ∃ Q b, P ++ false :: List.replicate k true = Q ++ [b] := by
      rcases (P ++ false :: List.replicate k true).eq_nil_or_concat with h | ⟨Q, b, h⟩
      · simp at h
      · exact ⟨Q, b, by simpa using h⟩
    have h1 := incTB b (1 :: (Z ++ 1 :: (pv Q ++ [2]))) (2 :: R) (by simp [W123.w0 hZ]) (by simp [hR])
    have h2 := ih (2 :: 2 :: R) (by simp [hR])
    have e2 : P ++ false :: List.replicate (k + 1) true = Q ++ [b, true] := by
      rw [List.replicate_succ', ← List.cons_append, ← List.append_assoc, e]; simp
    rw [e2]
    rw [e] at h2
    rw [List.replicate_succ']
    simp only [pv_append, pv_cons, pv_nil, cv_t, cv_f, List.append_assoc, List.cons_append,
      List.nil_append, List.singleton_append] at *
    exact h1.trans h2

/-- The carry through a row of `1`s. -/
theorem carryRow (X : List Nat) (hX : W0123 X) : ∀ k R, W0123 R →
    LL.Reach (hd QHadamard.«INCv» (X ++ 1 :: pv (List.replicate (k + 1) true)) (2 :: R))
      (hd QHadamard.«INCv» (X ++ [1, 2, 3]) (pv (List.replicate k false) ++ 2 :: R)) := by
  intro k
  induction k with
  | zero => intro R _; simpa using LTM.Reach.refl LL _
  | succ k ih =>
    intro R hR
    have h1 := incTB true (X ++ 1 :: (pv (List.replicate k true) ++ [2])) (2 :: R) (by simp [hX]) (by simp [hR])
    have h2 := ih (2 :: 2 :: R) (by simp [hR])
    rw [List.replicate_succ' (n := k + 1), List.replicate_succ' (n := k) (a := true),
      List.replicate_succ' (n := k) (a := false)]
    rw [List.replicate_succ' (n := k)] at h2
    simp only [pv_append, pv_cons, pv_nil, cv_t, cv_f, List.append_assoc, List.cons_append,
      List.nil_append, List.singleton_append] at *
    exact h1.trans h2

theorem prs_pv' (r : List Bool) (R : List Nat) : 2 :: (prs r 2 ++ R) = pv r ++ 2 :: R := by
  rw [← List.cons_append, prs_pv]; simp

theorem mat_snoc_pv (rs : List (List Bool)) (r : List Bool) (R : List Nat) :
    mat (rs ++ [r]) ++ R = mat rs ++ 1 :: (pv r ++ 2 :: R) := by
  simp [rowE, prs_pv']

/-- The increment of the cleared rows `rs0 ++ [r]`, the head on the last entry. -/
theorem incAll (n : Nat) (hn : 1 ≤ n) : ∀ m rs0 r R, rs0.length = m → (∀ x ∈ rs0, x.length = n) →
    r.length = n → W0123 R →
    (false ∈ (rs0 ++ [r]).flatten → ∃ rs', (∀ x ∈ rs', x.length = n) ∧ rs'.length = rs0.length + 1 ∧
        rs'.flatten = bump (rs0 ++ [r]).flatten ∧
        LL.Reach (hd QHadamard.«INCv» (1 :: (List.replicate n 3 ++ mat rs0 ++ 1 :: pv r)) (2 :: R))
          (hdR QHadamard.«SF1» [1] (List.replicate n 3 ++ mat rs' ++ R))) ∧
    (false ∉ (rs0 ++ [r]).flatten → ∃ L' R',
        LL.Reach (hd QHadamard.«INCv» (1 :: (List.replicate n 3 ++ mat rs0 ++ 1 :: pv r)) (2 :: R))
          (hd QHadamard.«INCz» (L' ++ [3]) R')) := by
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  intro m
  induction m with
  | zero =>
    intro rs0 r R h0 _ hr hR
    obtain rfl := List.eq_nil_of_length_eq_zero h0
    by_cases hf : false ∈ r
    · obtain ⟨P, k, rfl⟩ := split_false r hf
      refine ⟨fun _ => ⟨[P ++ true :: List.replicate k false], by simp_all, rfl, ?_, ?_⟩, fun h => absurd (by simpa using hf) h⟩
      · simp [bump_split]
      · have h := incRow (List.replicate (n' + 1) 3) (by simp) P k R hR
        simpa [rowE, prs_pv'] using h
    · have e := all_true r hf
      rw [hr] at e
      subst e
      refine ⟨fun h => absurd (by simpa using h) hf, fun _ => ?_⟩
      have h1 := carryRow (1 :: List.replicate (n' + 1) 3) (by simp) n' R hR
      have h2 := incHalt (1 :: List.replicate n' 3) (pv (List.replicate n' false) ++ 2 :: R) (by simp) (by simp [hR])
      refine ⟨1 :: List.replicate n' 3, 1 :: 2 :: 2 :: (pv (List.replicate n' false) ++ 2 :: R), ?_⟩
      rw [List.replicate_succ' (n := n') (a := 3)] at h1 ⊢
      simp only [mat_nil, List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
        List.singleton_append] at *
      exact h1.trans h2
  | succ m ih =>
    intro rs0 r R h0 hrs hr hR
    by_cases hf : false ∈ r
    · obtain ⟨P, k, rfl⟩ := split_false r hf
      refine ⟨fun _ => ⟨rs0 ++ [P ++ true :: List.replicate k false], ?_, by simp, ?_, ?_⟩,
        fun h => absurd (by simp [hf]) h⟩
      · intro x hx
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with hx | rfl
        · exact hrs x hx
        · simpa using hr
      · simp only [List.flatten_append, List.flatten_singleton]
        rw [show rs0.flatten ++ (P ++ false :: List.replicate k true) =
          (rs0.flatten ++ P) ++ false :: List.replicate k true by simp, bump_split]
        simp
      · have h := incRow (List.replicate (n' + 1) 3 ++ mat rs0) (by simp) P k R hR
        simp only [List.append_assoc, mat_snoc_pv]
        simpa using h
    · have e := all_true r hf
      rw [hr] at e
      subst e
      rcases rs0.eq_nil_or_concat with rfl | ⟨rs1, r2, rfl⟩
      · simp at h0
      simp only [List.concat_eq_append] at *
      have hr2 : r2.length = n' + 1 := hrs r2 (by simp)
      rcases r2.eq_nil_or_concat with rfl | ⟨r0, b, rfl⟩
      · simp at hr2
      simp only [List.concat_eq_append] at *
      have h1 := carryRow (1 :: (List.replicate (n' + 1) 3 ++ mat (rs1 ++ [r0 ++ [b]]))) (by simp) n' R hR
      have h2 := crossB b (1 :: (List.replicate (n' + 1) 3 ++ mat rs1 ++ 1 :: (pv r0 ++ [2])))
        (pv (List.replicate n' false) ++ 2 :: R) (by simp) (by simp [hR])
      obtain ⟨i1, i2⟩ := ih rs1 (r0 ++ [b]) (rowE 2 [] (List.replicate (n' + 1) false) ++ R)
        (by simpa using h0) (fun x hx => hrs x (by simp [hx])) hr2 (by simp [hR])
      have e2 : mat (rs1 ++ [r0 ++ [b]]) = mat rs1 ++ 1 :: (pv r0 ++ [2, cv b, 2]) := by
        rw [← List.append_nil (mat (rs1 ++ _)), mat_snoc_pv]; simp
      have e3 : 2 :: 1 :: 2 :: 2 :: (pv (List.replicate n' false) ++ 2 :: R) =
          2 :: (rowE 2 [] (List.replicate (n' + 1) false) ++ R) := by
        simp [rowE, List.replicate_succ, prs_pv']
      rw [e2] at h1 ⊢
      have hfl : (rs1 ++ [r0 ++ [b]] ++ [List.replicate (n' + 1) true]).flatten =
          (rs1 ++ [r0 ++ [b]]).flatten ++ List.replicate (n' + 1) true := by simp
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have hf' : false ∈ (rs1 ++ [r0 ++ [b]]).flatten := by
          rw [hfl] at h; simpa using h
        obtain ⟨rs', hrs', hlen, hflat, hreach⟩ := i1 hf'
        refine ⟨rs' ++ [List.replicate (n' + 1) false], ?_, by simp [hlen], ?_, ?_⟩
        · intro x hx
          simp only [List.mem_append, List.mem_singleton] at hx
          rcases hx with hx | rfl
          · exact hrs' x hx
          · simp
        · rw [hfl, bump_suffix _ hf', ← hflat]; simp
        · have h3 : LL.Reach (hd QHadamard.«INCv» (1 :: (List.replicate (n' + 1) 3 ++ mat rs1 ++ 1 :: pv (r0 ++ [b])))
              (2 :: (rowE 2 [] (List.replicate (n' + 1) false) ++ R)))
              (hdR QHadamard.«SF1» [1] (List.replicate (n' + 1) 3 ++ mat rs' ++
                (rowE 2 [] (List.replicate (n' + 1) false) ++ R))) := hreach
          rw [← e3] at h3
          simp only [pv_append, pv_cons, pv_nil, mat_append, mat_cons, mat_nil, List.append_nil,
            List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at *
          exact h1.trans (h2.trans h3)
      · have hf' : false ∉ (rs1 ++ [r0 ++ [b]]).flatten := by
          rw [hfl] at h; simpa using h
        obtain ⟨L', R', h3⟩ := i2 hf'
        refine ⟨L', R', ?_⟩
        rw [← e3] at h3
        simp only [pv_append, pv_cons, pv_nil, mat_append, mat_cons, mat_nil, List.append_nil,
          List.append_assoc, List.cons_append, List.nil_append, List.singleton_append] at *
        exact h1.trans (h2.trans h3)

/-! ## Candidates -/

/-- A candidate: the rows `rs`, rows 1 and 2 flagged. -/
def Cnd (n : Nat) : List (List Bool) → ZC
  | r1 :: r2 :: rest => hdR QHadamard.«CAt» [] (tapeK n [] r1 [] r2 rest)
  | _ => hdR QHadamard.«CAt» [] []

/-- Orthogonal rows. -/
abbrev Orth (rs : List (List Bool)) : Prop := List.Pairwise (fun r s => ZC.agree r s = 0) rs

theorem sfStep (n : Nat) (r1 r2 : List Bool) (rest : List (List Bool)) :
    LL.Reach (hdR QHadamard.«SF1» [1] (List.replicate n 3 ++ mat (r1 :: r2 :: rest)))
      (Cnd n (r1 :: r2 :: rest)) := by
  have h := sf (prs r1 2) (prs r2 2 ++ mat rest) n (by simp) (by simp)
  simp only [Cnd, tapeK, rl_nil, mat_cons, rowE, prs_nil, List.nil_append, List.append_assoc,
    List.cons_append] at *
  exact h

/-- One candidate: orthogonal, on to the order `n + 4`; otherwise the next candidate, or the halt. -/
theorem candStep (n : Nat) (hn : 2 ≤ n) (rs : List (List Bool)) (hl : rs.length = n)
    (hr : ∀ r ∈ rs, r.length = n) :
    (Orth rs → LL.Reach (Cnd n rs) (hdR QHadamard.«BA» (1 :: List.replicate (n + 4) 3) [])) ∧
    (¬ Orth rs → false ∈ rs.flatten → ∃ rs', (∀ r ∈ rs', r.length = n) ∧ rs'.length = n ∧
      rs'.flatten = bump rs.flatten ∧ LL.Reach (Cnd n rs) (Cnd n rs')) ∧
    (¬ Orth rs → false ∉ rs.flatten → ∃ L' R', LL.Reach (Cnd n rs) (hd QHadamard.«INCz» (L' ++ [3]) R')) := by
  obtain ⟨r1, r2, rest, rfl⟩ : ∃ r1 r2 rest, rs = r1 :: r2 :: rest := by
    match rs, hl with
    | r1 :: r2 :: rest, _ => exact ⟨r1, r2, rest, rfl⟩
    | [], h => simp at h; omega
    | [_], h => simp at h; omega
  obtain ⟨o1, o2⟩ := outer n (by omega) rest [] r1 r2 (by simp) (hr r1 (by simp)) (hr r2 (by simp))
    (fun r h => hr r (by simp [h]))
  refine ⟨o1, fun ho hf => ?_, fun ho hf => ?_⟩
  all_goals
    have h1 := o2 ho
    simp only [List.nil_append] at h1
    obtain ⟨rs0, r, e⟩ : ∃ rs0 r, r1 :: r2 :: rest = rs0 ++ [r] := by
      rcases (r1 :: r2 :: rest).eq_nil_or_concat with h | ⟨rs0, r, h⟩
      · simp at h
      · exact ⟨rs0, r, by simpa using h⟩
    have hr' : r.length = n := hr r (by rw [e]; simp)
    have hrs0 : ∀ x ∈ rs0, x.length = n := fun x hx => hr x (by rw [e]; simp [hx])
    obtain ⟨i1, i2⟩ := incAll n (by omega) rs0.length rs0 r [] rfl hrs0 hr' (by simp)
    unfold FailC at h1
    rw [e, dropLast_mat] at h1
    simp only [List.append_assoc] at h1 i1 i2
  · obtain ⟨rs', h2, h3, h4, h5⟩ := i1 (by rw [← e]; exact hf)
    have hlen : rs'.length = n := by
      have := congrArg List.length e
      simp only [List.length_cons, List.length_append, List.length_nil] at this hl; omega
    obtain ⟨x1, x2, xs, rfl⟩ : ∃ x1 x2 xs, rs' = x1 :: x2 :: xs := by
      match rs', hlen with
      | x1 :: x2 :: xs, _ => exact ⟨x1, x2, xs, rfl⟩
      | [], h => simp at h; omega
      | [_], h => simp at h; omega
    refine ⟨x1 :: x2 :: xs, h2, hlen, by rw [h4, ← e], h1.trans (h5.trans ?_)⟩
    simpa using sfStep n x1 x2 xs
  · obtain ⟨L', R', h2⟩ := i2 (by rw [← e]; exact hf)
    exact ⟨L', R', h1.trans h2⟩

/-! ## The counter -/

/-- The value of an entry list, the most significant entry first. -/
def val : List Bool → Nat
  | [] => 0
  | b :: l => (if b then 2 ^ l.length else 0) + val l

theorem val_append (l l' : List Bool) : val (l ++ l') = val l * 2 ^ l'.length + val l' := by
  induction l with
  | nil => simp [val]
  | cons b l ih =>
    simp only [List.cons_append, val, List.length_append, ih, Nat.pow_add, Nat.add_mul]
    cases b <;> simp [Nat.add_assoc, Nat.mul_comm]

theorem val_rep_true (k : Nat) : val (List.replicate k true) = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, val, ite_true, List.length_replicate, ih, Nat.pow_succ]
    have := Nat.two_pow_pos k
    omega

theorem val_rep_false (k : Nat) : val (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, val, ih]

theorem val_lt (l : List Bool) : val l < 2 ^ l.length := by
  induction l with
  | nil => simp [val]
  | cons b l ih =>
    simp only [val, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem val_inj : ∀ l l' : List Bool, l.length = l'.length → val l = val l' → l = l' := by
  intro l
  induction l with
  | nil => intro l' h _; cases l' with | nil => rfl | cons => simp at h
  | cons b l ih =>
    intro l' h hv
    cases l' with
    | nil => simp at h
    | cons b' l' =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at h
      have h1 := val_lt l
      have h2 := val_lt l'
      simp only [val] at hv
      rw [h] at hv h1
      cases b <;> cases b' <;> simp at hv
      · rw [ih l' h hv]
      · omega
      · omega
      · rw [ih l' h hv]

theorem length_bumpR : ∀ l : List Bool, (bumpR l).length = l.length
  | [] => rfl
  | true :: t => by simp [bumpR, length_bumpR t]
  | false :: t => rfl

theorem length_bump (l : List Bool) : (bump l).length = l.length := by
  simp [bump, length_bumpR]

theorem val_bump (l : List Bool) (h : false ∈ l) : val (bump l) = val l + 1 := by
  obtain ⟨P, k, rfl⟩ := split_false l h
  rw [bump_split, val_append, val_append]
  simp only [List.length_cons, List.length_replicate, val, ite_true, Bool.false_eq_true, ite_false,
    val_rep_true, val_rep_false, Nat.zero_add, Nat.add_zero]
  have := Nat.two_pow_pos k
  omega

/-- The `k`-th candidate. -/
def cur (N : Nat) : Nat → List Bool
  | 0 => List.replicate N false
  | k + 1 => bump (cur N k)

theorem false_of_lt (l : List Bool) (h : val l + 1 < 2 ^ l.length) : false ∈ l := by
  refine Classical.byContradiction fun hf => ?_
  have e := all_true l hf
  have := val_rep_true l.length
  rw [← e] at this
  omega

theorem cur_spec (N : Nat) : ∀ k, k < 2 ^ N → (cur N k).length = N ∧ val (cur N k) = k := by
  intro k
  induction k with
  | zero => intro _; simp [cur, val_rep_false]
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    have hf : false ∈ cur N k := false_of_lt _ (by rw [h1, h2]; exact hk)
    exact ⟨by simp [cur, length_bump, h1], by simp [cur, val_bump _ hf, h2]⟩

theorem flat_inj (n : Nat) (hn : 1 ≤ n) : ∀ rs rs' : List (List Bool), (∀ r ∈ rs, r.length = n) →
    (∀ r ∈ rs', r.length = n) → rs.flatten = rs'.flatten → rs = rs' := by
  intro rs
  induction rs with
  | nil =>
    intro rs' _ h' e
    cases rs' with
    | nil => rfl
    | cons r rs' =>
      have := h' r (by simp)
      have e2 := congrArg List.length e
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil] at e2; omega
  | cons r rs ih =>
    intro rs' h h' e
    cases rs' with
    | nil =>
      have := h r (by simp)
      have e2 := congrArg List.length e
      simp only [List.flatten_cons, List.flatten_nil, List.length_append, List.length_nil] at e2; omega
    | cons r' rs' =>
      simp only [List.flatten_cons] at e
      obtain ⟨e1, e2⟩ := List.append_inj e (by rw [h r (by simp), h' r' (by simp)])
      rw [e1, ih rs' (fun x hx => h x (by simp [hx])) (fun x hx => h' x (by simp [hx])) e2]

theorem length_flatten (n : Nat) : ∀ rs : List (List Bool), (∀ r ∈ rs, r.length = n) →
    rs.flatten.length = rs.length * n := by
  intro rs
  induction rs with
  | nil => simp
  | cons r rs ih =>
    intro h
    rw [List.flatten_cons, List.length_append, ih (fun x hx => h x (by simp [hx])), h r (by simp),
      List.length_cons, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-! ## An order -/

theorem flatten_zr (n : Nat) : ∀ m, (List.replicate m (zr n)).flatten = zr (m * n) := by
  intro m
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, List.flatten_cons, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm, rep_add]

/-- Every candidate before the first orthogonal one fails; that one leads to the order `n + 4`. -/
theorem hasHad (n : Nat) (hn : 2 ≤ n) (M : List (List Bool)) (hM : ZC.IsHadamard n M) :
    LL.Reach (Cnd n (List.replicate n (zr n))) (hdR QHadamard.«BA» (1 :: List.replicate (n + 4) 3) []) := by
  obtain ⟨hl, hr, ho⟩ := hM
  have hlen : M.flatten.length = n * n := by rw [length_flatten n M hr, hl]
  have hv : val M.flatten < 2 ^ (n * n) := hlen ▸ val_lt _
  have P : ∀ k, k ≤ val M.flatten → (∃ rs, (∀ r ∈ rs, r.length = n) ∧ rs.length = n ∧
      rs.flatten = cur (n * n) k ∧ LL.Reach (Cnd n (List.replicate n (zr n))) (Cnd n rs)) ∨
      LL.Reach (Cnd n (List.replicate n (zr n))) (hdR QHadamard.«BA» (1 :: List.replicate (n + 4) 3) []) := by
    intro k
    induction k with
    | zero =>
      intro _
      left
      exact ⟨List.replicate n (zr n), by simp, by simp, by simp [cur, flatten_zr], LTM.Reach.refl LL _⟩
    | succ k ih =>
      intro hk
      rcases ih (by omega) with ⟨rs, h1, h2, h3, h4⟩ | h
      · obtain ⟨c1, c2, -⟩ := candStep n hn rs h2 h1
        by_cases ho' : Orth rs
        · exact Or.inr (h4.trans (c1 ho'))
        · obtain ⟨hc1, hc2⟩ := cur_spec (n * n) k (by omega)
          have hf : false ∈ rs.flatten := by rw [h3]; exact false_of_lt _ (by rw [hc1, hc2]; omega)
          obtain ⟨rs', r1, r2, r3, r4⟩ := c2 ho' hf
          exact Or.inl ⟨rs', r1, r2, by rw [r3, h3]; rfl, h4.trans r4⟩
      · exact Or.inr h
  rcases P _ (Nat.le_refl _) with ⟨rs, h1, h2, h3, h4⟩ | h
  · obtain ⟨hc1, hc2⟩ := cur_spec (n * n) _ hv
    have e1 : cur (n * n) (val M.flatten) = M.flatten := val_inj _ _ (by rw [hc1, hlen]) hc2
    have e2 : rs = M := flat_inj n (by omega) rs M h1 hr (by rw [h3, e1])
    subst e2
    exact h4.trans ((candStep n hn rs h2 h1).1 ho)
  · exact h

/-- No order-`n` Hadamard matrix: every candidate fails, and the counter overflows. -/
theorem noHad (n : Nat) (hn : 2 ≤ n) (hM : ¬ ∃ M, ZC.IsHadamard n M) :
    ∃ L' R', LL.Reach (Cnd n (List.replicate n (zr n))) (hd QHadamard.«INCz» (L' ++ [3]) R') := by
  have P : ∀ k, k < 2 ^ (n * n) → ∃ rs, (∀ r ∈ rs, r.length = n) ∧ rs.length = n ∧
      rs.flatten = cur (n * n) k ∧ LL.Reach (Cnd n (List.replicate n (zr n))) (Cnd n rs) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨List.replicate n (zr n), by simp, by simp, by simp [cur, flatten_zr], LTM.Reach.refl LL _⟩
    | succ k ih =>
      intro hk
      obtain ⟨rs, h1, h2, h3, h4⟩ := ih (by omega)
      obtain ⟨-, c2, -⟩ := candStep n hn rs h2 h1
      have ho' : ¬ Orth rs := fun ho => hM ⟨rs, h2, h1, ho⟩
      obtain ⟨hc1, hc2⟩ := cur_spec (n * n) k (by omega)
      have hf : false ∈ rs.flatten := by rw [h3]; exact false_of_lt _ (by rw [hc1, hc2]; omega)
      obtain ⟨rs', r1, r2, r3, r4⟩ := c2 ho' hf
      exact ⟨rs', r1, r2, by rw [r3, h3]; rfl, h4.trans r4⟩
  have hp := Nat.two_pow_pos (n * n)
  obtain ⟨rs, h1, h2, h3, h4⟩ := P (2 ^ (n * n) - 1) (by omega)
  obtain ⟨-, -, c3⟩ := candStep n hn rs h2 h1
  have ho' : ¬ Orth rs := fun ho => hM ⟨rs, h2, h1, ho⟩
  have hf : false ∉ rs.flatten := by
    intro hf
    obtain ⟨hc1, hc2⟩ := cur_spec (n * n) (2 ^ (n * n) - 1) (by omega)
    rw [h3] at hf
    have e := val_bump _ hf
    have := val_lt (bump (cur (n * n) (2 ^ (n * n) - 1)))
    rw [length_bump, hc1] at this
    omega
  obtain ⟨L', R', h5⟩ := c3 ho' hf
  exact ⟨L', R', h4.trans h5⟩

theorem build' (n : Nat) (hn : 2 ≤ n) : LL.Reach (hdR QHadamard.«BA» (1 :: List.replicate n 3) [])
    (Cnd n (List.replicate n (zr n))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have h := build m
  have e : Kp (m + 2) [] (zr (m + 2)) [] (zr (m + 2)) (List.replicate m (zr (m + 2))) =
      hdR QHadamard.«CAt» [] (tapeK (m + 2) [] (zr (m + 2)) [] (zr (m + 2)) (List.replicate m (zr (m + 2)))) := by
    simp [Kp, tapeK, rowE]
  rw [e] at h
  exact h

/-! ## The run -/

/-- A run of at least one step. -/
def Reach1 (c c' : ZC) : Prop := ∃ k, 0 < k ∧ LL.zrun k c = some c'

theorem Reach1.of {a b c : ZC} (h1 : LL.Reach a b) (hq : a.q ≠ b.q) (h2 : LL.Reach b c) : Reach1 a c := by
  obtain ⟨n, hn, e1⟩ := reach_pos h1 hq
  obtain ⟨m, e2⟩ := h2
  exact ⟨n + m, by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

/-- The order `n`, from its start. -/
def cfgBA (n : Nat) : ZC := hdR QHadamard.«BA» (1 :: List.replicate n 3) []

/-- With a Hadamard matrix of every order before `4 (k + 1)`, the machine reaches that order. -/
theorem reachM : ∀ k, (∀ j, j < k → ∃ M, ZC.IsHadamard (4 * (j + 1)) M) →
    ∃ t, k ≤ t ∧ LL.zconf t = some (cfgBA (4 * (k + 1))) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨m, hm⟩ := init
    exact ⟨0 + m, Nat.zero_le _, (zconf_add LL 0 m rfl hm).1⟩
  | succ k ih =>
    intro hc
    obtain ⟨t, ht, h⟩ := ih fun j hj => hc j (by omega)
    obtain ⟨M, hM⟩ := hc k (by omega)
    obtain ⟨m, hm, e⟩ := Reach1.of (build' (4 * (k + 1)) (by omega))
      (by show QHadamard.«BA» ≠ QHadamard.«CAt»; decide) (hasHad (4 * (k + 1)) (by omega) M hM)
    rw [show 4 * (k + 1) + 4 = 4 * (k + 1 + 1) by omega] at e
    exact ⟨t + m, by omega, (zconf_add LL t m h e).1⟩

theorem hd_R0 (q : Nat) (A R : List Nat) (x : Nat) : (hd q (A ++ [x]) R).R 0 = x := by
  simp [hd, atL, SC.den, dL, Item.den, List.reverse_append]
  rfl

theorem haltAt (k : Nat) (hb : ∀ j, j < k → ∃ M, ZC.IsHadamard (4 * (j + 1)) M)
    (hk : ¬ ∃ M, ZC.IsHadamard (4 * (k + 1)) M) :
    ∃ t c, hadamardLogic.conf t = some c ∧ (c.q, c.tape c.head) ∈ hadamardHalt := by
  obtain ⟨t, -, h0⟩ := reachM k hb
  obtain ⟨L', R', h1⟩ := noHad (4 * (k + 1)) (by omega) hk
  obtain ⟨m, hm⟩ := (build' (4 * (k + 1)) (by omega)).trans h1
  obtain ⟨c', hc', hrel⟩ := zconf_rel LL (t + m) _ (zconf_add LL t m h0 hm).1
  refine ⟨t + m, c', hc', ?_⟩
  have h1 : c'.q = QHadamard.«INCz» := by rw [hrel.q]; rfl
  have h2 : c'.tape c'.head = 3 := by
    have := hrel.R 0
    simp at this
    rw [this]
    exact hd_R0 _ L' R' 3
  rw [h1, h2]
  decide

theorem haltOf : ∀ n, (∃ k ≤ n, ¬ ∃ M, ZC.IsHadamard (4 * (k + 1)) M) →
    ∃ t c, hadamardLogic.conf t = some c ∧ (c.q, c.tape c.head) ∈ hadamardHalt := by
  intro n
  induction n with
  | zero =>
    rintro ⟨k, hk, h⟩
    obtain rfl : k = 0 := by omega
    exact haltAt 0 (fun j hj => absurd hj (Nat.not_lt_zero _)) h
  | succ n ih =>
    rintro ⟨k, hk, h⟩
    by_cases h' : ∃ k' ≤ n, ¬ ∃ M, ZC.IsHadamard (4 * (k' + 1)) M
    · exact ih h'
    · have hk' : k = n + 1 := Nat.le_antisymm hk (Nat.not_lt.1 fun hlt => h' ⟨k, by omega, h⟩)
      subst hk'
      exact haltAt (n + 1) (fun j hj => Classical.byContradiction fun hc => h' ⟨j, by omega, hc⟩) h

end ZP.HD

/-- The Hadamard machine halts iff some order `4 k` (`k ≥ 1`) has no Hadamard matrix. -/
theorem ZC.hadamardHalts_iff : ZC.Halts ZC.hadamardMachine ↔ ¬ ZC.Hadamard := by
  refine ZP.hadamard_halts_iff ZC.Hadamard (fun hH k => ?_) (fun hH => ?_)
  · obtain ⟨t, hk, h⟩ := ZP.HD.reachM k fun j _ => hH j
    obtain ⟨y, hy⟩ := ZP.Cry.zconf_pre' _ k (t - k) _ (by rw [Nat.add_sub_cancel' hk]; exact h)
    obtain ⟨c, hc, -⟩ := ZP.zconf_rel _ k y hy
    exact ⟨c, hc⟩
  · have : ∃ k, ¬ ∃ M, ZC.IsHadamard (4 * (k + 1)) M := Classical.byContradiction fun h =>
      hH fun k => Classical.byContradiction fun hc => h ⟨k, hc⟩
    obtain ⟨k, h⟩ := this
    exact ZP.HD.haltOf k ⟨k, Nat.le_refl _, h⟩
