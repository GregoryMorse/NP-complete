module

public import ZP.Cryptid.GracefulSeg
public import ZP.Cryptid.CertGraceful

@[expose] public section

/-!
# The graceful tree machine halts iff some tree has no graceful labeling

`gracefulLogic` (`cryptids/graceful.py`) keeps `T M N  M f G .. G  M f G .. G ..` on its tape: a
signed unary tally `T`, `n` in unary (its first cell the check mode), and `n` rows of `w = n - 1`
groups `G = m v d e r` after a flag `f`. Row `i` holds, in thermometer codes over its groups, the
label `v = L_i`, the fixed `e = i`, the parent offset `r = r_i` (the parent is `i - r_i`), the
difference `d` and a mark `m`. For `n = 2, 3, …` it runs through the trees (the `r`) and, for
each, the labelings (the `v`) in odometer order: a column sweep on the tally checks that the
labels, then the differences `|L_i - L_(i - r_i)|` (computed into `d`) are permutations of
`0, …, n - 1`. A graceful labeling sends it to the next tree; the labelings running out, the halt.
The segments are `ZP/Cryptid/GracefulSeg.lean` (`formal/scripts/gen_graceful.py`).
-/

namespace ZP.GT

open ZP.Cry

/-- List normal form. -/
theorem rep_add {α : Type} (m k : Nat) (x : α) :
    List.replicate (m + k) x = List.replicate m x ++ List.replicate k x :=
  List.replicate_append_replicate.symm

/-! ## Tape basics -/

theorem hdR_eq'' (q : Nat) (A R : List Nat) :
    hdR q A R = ⟨q, sapp A.reverse blank, sapp R blank⟩ := by
  show (⟨q, sapp (dL [A, R] [.blk 0 .id]) blank, sapp (dR [A, R] [.blk 1 .id]) blank⟩ : ZC) = _
  rw [dW_blk0, dW_blk1]

theorem hdR_cons0 (q : Nat) (A R : List Nat) : hdR q (0 :: A) R = hdR q A R := by
  rw [hdR_eq'', hdR_eq'']
  simp only [List.reverse_cons, sapp_append]
  show (⟨q, sapp A.reverse (scons 0 blank), sapp R blank⟩ : ZC) = _
  rw [scons_blank]

theorem hdR_rep0 (q k : Nat) (A R : List Nat) : hdR q (List.replicate k 0 ++ A) R = hdR q A R := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ, List.cons_append, hdR_cons0, ih]

@[simp] theorem cv_t : cv true = 3 := rfl
@[simp] theorem cv_f : cv false = 2 := rfl

/-! ## Encodings -/

/-- A group: mark, label, difference, index, parent offset (one column of each). -/
structure Gp where
  m : Bool
  v : Bool
  d : Bool
  e : Bool
  r : Bool

/-- A group's cells. -/
def ge (g : Gp) : List Nat := [cv g.m, cv g.v, cv g.d, cv g.e, cv g.r]

/-- A row's groups. -/
def gs (l : List Gp) : List Nat := l.flatMap ge

/-- A row: its flag and groups. -/
abbrev Row := Bool × List Gp

/-- Rows from the first flag on, each with the `M` after it. -/
def rl (A : List Row) : List Nat := A.flatMap fun x => cv x.1 :: (gs x.2 ++ [1])

/-- Rows, each `M f groups`. -/
def mt (A : List Row) : List Nat := A.flatMap fun x => 1 :: cv x.1 :: gs x.2

@[simp] theorem gs_nil : gs [] = [] := rfl
@[simp] theorem gs_cons (g : Gp) (l : List Gp) : gs (g :: l) = ge g ++ gs l := rfl
@[simp] theorem gs_append (l l' : List Gp) : gs (l ++ l') = gs l ++ gs l' := by simp [gs]
@[simp] theorem rl_nil : rl [] = [] := rfl
@[simp] theorem rl_cons (x : Row) (A : List Row) : rl (x :: A) = cv x.1 :: (gs x.2 ++ 1 :: rl A) := by
  simp [rl]
@[simp] theorem rl_append (A B : List Row) : rl (A ++ B) = rl A ++ rl B := by simp [rl]
@[simp] theorem mt_nil : mt [] = [] := rfl
@[simp] theorem mt_cons (x : Row) (A : List Row) : mt (x :: A) = 1 :: cv x.1 :: (gs x.2 ++ mt A) := by
  simp [mt]
@[simp] theorem mt_append (A B : List Row) : mt (A ++ B) = mt A ++ mt B := by simp [mt]

theorem mt_rl (A : List Row) (R : List Nat) : mt A ++ 1 :: R = 1 :: (rl A ++ R) := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [ih]

theorem mt_snoc (A : List Row) (x : Row) : mt (A ++ [x]) = 1 :: (rl A ++ cv x.1 :: gs x.2) := by
  rw [mt_append, show mt [x] = 1 :: cv x.1 :: gs x.2 by simp, mt_rl]

/-! Word membership. -/

theorem cv_lt (b : Bool) : cv b < 4 := by cases b <;> decide
theorem cv_w2 (b : Bool) : cv b = 2 ∨ cv b = 3 := by cases b <;> decide

@[simp] theorem w0_nil : W0123 [] := W0123.nil
@[simp] theorem w0_app {u v : List Nat} : W0123 (u ++ v) ↔ W0123 u ∧ W0123 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
    fun h => W0123.app h.1 h.2⟩
@[simp] theorem w0_cons {a : Nat} {u : List Nat} : W0123 (a :: u) ↔ a < 4 ∧ W0123 u :=
  ⟨fun h => ⟨by have := h a (by simp); simp [S0123] at this; omega, fun b hb => h b (by simp [hb])⟩,
    fun h => W0123.cons h.1 h.2⟩
@[simp] theorem w0_rep {k a : Nat} (ha : a < 4) : W0123 (List.replicate k a) := W0123.rep ha
@[simp] theorem w1_nil : W123 [] := W123.nil
@[simp] theorem w1_app {u v : List Nat} : W123 (u ++ v) ↔ W123 u ∧ W123 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
    fun h => W123.app h.1 h.2⟩
@[simp] theorem w1_cons {a : Nat} {u : List Nat} : W123 (a :: u) ↔ (a = 1 ∨ a = 2 ∨ a = 3) ∧ W123 u :=
  ⟨fun h => ⟨by have := h a (by simp); simpa [S123] using this, fun b hb => h b (by simp [hb])⟩,
    fun h => W123.cons h.1 h.2⟩
@[simp] theorem w1_rep {k a : Nat} (ha : a = 1 ∨ a = 2 ∨ a = 3) : W123 (List.replicate k a) := W123.rep ha
@[simp] theorem w2_nil : W23 [] := W23.nil
@[simp] theorem w2_app {u v : List Nat} : W23 (u ++ v) ↔ W23 u ∧ W23 v :=
  ⟨fun h => ⟨fun a ha => h a (List.mem_append_left _ ha), fun a ha => h a (List.mem_append_right _ ha)⟩,
    fun h => W23.app h.1 h.2⟩
@[simp] theorem w2_cons {a : Nat} {u : List Nat} : W23 (a :: u) ↔ (a = 2 ∨ a = 3) ∧ W23 u :=
  ⟨fun h => ⟨by have := h a (by simp); simpa [S23] using this, fun b hb => h b (by simp [hb])⟩,
    fun h => W23.cons h.1 h.2⟩
@[simp] theorem w2_rep {k a : Nat} (ha : a = 2 ∨ a = 3) : W23 (List.replicate k a) := by
  induction k with
  | zero => exact W23.nil
  | succ k ih => exact W23.cons ha ih

@[simp] theorem cv_lt' (b : Bool) : cv b < 4 := cv_lt b
@[simp] theorem cv_w1 (b : Bool) : cv b = 1 ∨ cv b = 2 ∨ cv b = 3 := by cases b <;> decide
@[simp] theorem cv_w2' (b : Bool) : cv b = 2 ∨ cv b = 3 := cv_w2 b

theorem w20 {u : List Nat} (h : W23 u) : W0123 u := W123.w0 (W23.w h)

@[simp] theorem w2_ge (g : Gp) : W23 (ge g) := by simp [ge]
@[simp] theorem w2_gs (l : List Gp) : W23 (gs l) := by
  induction l with
  | nil => simp
  | cons g l ih => simp [ih]
@[simp] theorem w1_gs (l : List Gp) : W123 (gs l) := W23.w (w2_gs l)
@[simp] theorem w0_gs (l : List Gp) : W0123 (gs l) := W123.w0 (w1_gs l)
@[simp] theorem w0_ge (g : Gp) : W0123 (ge g) := W123.w0 (W23.w (w2_ge g))
@[simp] theorem w1_mt (A : List Row) : W123 (mt A) := by
  induction A with
  | nil => simp
  | cons x A ih => simp [ih]
@[simp] theorem w0_mt (A : List Row) : W0123 (mt A) := W123.w0 (w1_mt A)
@[simp] theorem w1_rl (A : List Row) : W123 (rl A) := by
  induction A with
  | nil => simp
  | cons x A ih => simp [ih]
@[simp] theorem w0_rl (A : List Row) : W0123 (rl A) := W123.w0 (w1_rl A)

/-! ## Passes -/

/-- A pass of the state `q` over groups, each `g` (with `P g`) turned into `φ g`. -/
theorem gpass (q : Nat) (P : Gp → Prop) (φ : Gp → Gp)
    (hg : ∀ g, P g → ∀ L R, W0123 L → W0123 R → LL.Reach (hdR q L (ge g ++ R)) (hdR q (L ++ ge (φ g)) R)) :
    ∀ l : List Gp, (∀ g ∈ l, P g) → ∀ L R, W0123 L → W0123 R →
      LL.Reach (hdR q L (gs l ++ R)) (hdR q (L ++ gs (l.map φ)) R) := by
  intro l
  induction l with
  | nil => intro _ L R _ _; simpa using LTM.Reach.refl LL _
  | cons g l ih =>
    intro hl L R hL hR
    have h1 := hg g (hl g (by simp)) L (gs l ++ R) hL (by simp [hR])
    have h2 := ih (fun x hx => hl x (by simp [hx])) (L ++ ge (φ g)) R (by simp [hL]) hR
    simp only [gs_cons, List.map_cons, List.append_assoc] at *
    exact h1.trans h2

/-- A pass over rows: the flag by `qf` (into `ψ f`), the groups by `qm`, the `M` back to `qf`. -/
theorem rpass (qf qm : Nat) (P : Gp → Prop) (φ : Gp → Gp) (ψ : Bool → Bool)
    (hf : ∀ f L R, W0123 L → W0123 R → LL.Reach (hdR qf L (cv f :: R)) (hdR qm (L ++ [cv (ψ f)]) R))
    (hg : ∀ g, P g → ∀ L R, W0123 L → W0123 R → LL.Reach (hdR qm L (ge g ++ R)) (hdR qm (L ++ ge (φ g)) R))
    (hm : ∀ L R, W0123 L → W0123 R → LL.Reach (hdR qm L (1 :: R)) (hdR qf (L ++ [1]) R)) :
    ∀ A : List Row, (∀ x ∈ A, ∀ g ∈ x.2, P g) → ∀ L R, W0123 L → W0123 R →
      LL.Reach (hdR qf L (rl A ++ R)) (hdR qf (L ++ rl (A.map fun x => (ψ x.1, x.2.map φ))) R) := by
  intro A
  induction A with
  | nil => intro _ L R _ _; simpa using LTM.Reach.refl LL _
  | cons x A ih =>
    intro hA L R hL hR
    have h1 := hf x.1 L (gs x.2 ++ 1 :: (rl A ++ R)) hL (by simp [hR])
    have h2 := gpass qm P φ hg x.2 (hA x (by simp)) (L ++ [cv (ψ x.1)]) (1 :: (rl A ++ R))
      (by simp [hL, cv_lt]) (by simp [hR])
    have h3 := hm (L ++ [cv (ψ x.1)] ++ gs (x.2.map φ)) (rl A ++ R) (by simp [hL, cv_lt]) (by simp [hR])
    have h4 := ih (fun y hy => hA y (by simp [hy])) (L ++ [cv (ψ x.1)] ++ gs (x.2.map φ) ++ [1]) R
      (by simp [hL, cv_lt]) hR
    simp only [rl_cons, List.map_cons, List.append_assoc, List.cons_append, List.nil_append] at *
    exact h1.trans (h2.trans (h3.trans h4))

/-- Skipping rows of flag `f0`, for a state `q` that does it. -/
theorem rskip (q : Nat) (f0 : Bool)
    (hs : ∀ L X R, W0123 L → W23 X → W0123 R →
      LL.Reach (hdR q L (cv f0 :: (X ++ 1 :: R))) (hdR q (L ++ cv f0 :: (X ++ [1])) R)) :
    ∀ A : List Row, (∀ x ∈ A, x.1 = f0) → ∀ L R, W0123 L → W0123 R →
      LL.Reach (hdR q L (rl A ++ R)) (hdR q (L ++ rl A) R) := by
  intro A
  induction A with
  | nil => intro _ L R _ _; simpa using LTM.Reach.refl LL _
  | cons x A ih =>
    intro hA L R hL hR
    obtain ⟨f, l⟩ := x
    obtain rfl : f = f0 := hA (f, l) (by simp)
    have h1 := hs L (gs l) (rl A ++ R) hL (w2_gs l) (by simp [hR])
    have h2 := ih (fun y hy => hA y (by simp [hy])) (L ++ cv f :: (gs l ++ [1])) R (by simp [hL, cv_lt]) hR
    simp only [rl_cons, List.append_assoc, List.cons_append, List.nil_append] at *
    exact h1.trans h2


/-- A pass of `q` over rows, each flag `f` turned into `ψ f`, the groups skipped. -/
theorem rmap (q : Nat) (ψ : Bool → Bool)
    (hs : ∀ f L X R, W0123 L → W23 X → W0123 R →
      LL.Reach (hdR q L (cv f :: (X ++ 1 :: R))) (hdR q (L ++ cv (ψ f) :: (X ++ [1])) R)) :
    ∀ A : List Row, ∀ L R, W0123 L → W0123 R →
      LL.Reach (hdR q L (rl A ++ R)) (hdR q (L ++ rl (A.map fun x => (ψ x.1, x.2))) R) := by
  intro A
  induction A with
  | nil => intro L R _ _; simpa using LTM.Reach.refl LL _
  | cons x A ih =>
    intro L R hL hR
    obtain ⟨f, l⟩ := x
    have h1 := hs f L (gs l) (rl A ++ R) hL (w2_gs l) (by simp [hR])
    have h2 := ih (L ++ cv (ψ f) :: (gs l ++ [1])) R (by simp [hL, cv_lt]) hR
    simp only [rl_cons, List.map_cons, List.append_assoc, List.cons_append, List.nil_append] at *
    exact h1.trans h2

/-! ## The sweep -/

/-- The signed unary tally: `t` units `1`, or `-t` units `0`. -/
def Tenc : Int → List Nat
  | Int.ofNat k => List.replicate k 3
  | Int.negSucc k => List.replicate (k + 1) 2

theorem T_pm (k : Nat) : Tenc (Int.ofNat (k + 1) + -1) = List.replicate k 3 := by
  have : Int.ofNat (k + 1) + -1 = Int.ofNat k := by simp only [Int.ofNat_eq_natCast]; omega
  rw [this]; rfl
theorem T_n1 (k : Nat) : Tenc (Int.negSucc k + 1) = List.replicate k 2 := by cases k <;> rfl

@[simp] theorem w2_Tenc (t : Int) : W23 (Tenc t) := by cases t <;> simp [Tenc]
@[simp] theorem w1_Tenc (t : Int) : W123 (Tenc t) := W23.w (w2_Tenc t)
@[simp] theorem w0_Tenc (t : Int) : W0123 (Tenc t) := W123.w0 (w1_Tenc t)

/-- A column's contribution `d - e`. -/
def dl : Bool → Bool → Int
  | true, false => 1
  | false, true => -1
  | _, _ => 0

/-- A group marked. -/
def mk1 (g : Gp) : Gp := ⟨true, g.v, g.d, g.e, g.r⟩

/-- The sweep, at the next row: the tally, `n`'s cells, the rows. -/
def SC (t : Int) (N : List Nat) (A : List Row) : ZC := hdR QGraceful.«SWn» (Tenc t ++ [1]) (N ++ mt A)

theorem swCell (t : Int) (v d e r : Bool) (Y R : List Nat) (hY : W123 Y) (hR : W0123 R) :
    LL.Reach (hdR QGraceful.«SWm» (Tenc t ++ 1 :: Y) (ge ⟨false, v, d, e, r⟩ ++ R))
      (hdR QGraceful.«SWn» (Tenc (t + dl d e) ++ [1]) (Y ++ (ge ⟨true, v, d, e, r⟩ ++ R))) := by
  cases d <;> cases e
  · rw [show t + dl false false = t by simp [dl]]
    exact swEq0 v r (Tenc t) Y R (w2_Tenc t) hY hR
  · rcases t with (_ | k) | k
    · exact swTNz v r Y R hY hR
    · have h := swTNp v r Y R k hY hR
      simp only [List.cons_append] at h
      rw [hdR_cons0] at h
      rw [show Int.ofNat (k + 1) + dl false true = Int.ofNat (k + 1) + -1 from rfl, T_pm]
      exact h
    · exact swTNn v r Y R k hY hR
  · rcases t with (_ | k) | k
    · exact swTPz v r Y R hY hR
    · exact swTPp v r Y R k hY hR
    · have h := swTPn v r Y R k hY hR
      simp only [List.cons_append] at h
      rw [hdR_cons0] at h
      rw [show Int.negSucc k + dl true false = Int.negSucc k + 1 from rfl, T_n1]
      exact h
  · rw [show t + dl true true = t by simp [dl]]
    exact swEq1 v r (Tenc t) Y R (w2_Tenc t) hY hR

/-- One row of a column: flagged, its first unmarked group marked, the tally moved. -/
theorem rowStep (t : Int) (N : List Nat) (hN : W23 N) (A : List Row) (hA : ∀ x ∈ A, x.1 = true)
    (P : List Gp) (hP : ∀ g ∈ P, g.m = true) (g : Gp) (hg : g.m = false) (Q : List Gp) (C : List Row) :
    LL.Reach (SC t N (A ++ (false, P ++ g :: Q) :: C)) (SC (t + dl g.d g.e) N (A ++ (true, P ++ mk1 g :: Q) :: C)) := by
  obtain ⟨m, v, d, e, r⟩ := g
  simp only at hg
  subst hg
  have hmk : ∀ g : Gp, g.m = true → ∀ L R, W0123 L → W0123 R →
      LL.Reach (hdR QGraceful.«SWm» L (ge g ++ R)) (hdR QGraceful.«SWm» (L ++ ge (id g)) R) := by
    intro g hg L R hL hR
    obtain ⟨m, v, d, e, r⟩ := g
    simp only at hg
    subst hg
    exact swMk v d e r L R hL hR
  have h1 := swN (Tenc t ++ [1]) N (rl A ++ 2 :: (gs P ++ (ge ⟨false, v, d, e, r⟩ ++ (gs Q ++ mt C))))
    (by simp) hN (by simp)
  have h2 := rskip QGraceful.«SWf» true (fun L X R hL hX hR => swRow L X R hL hX hR) A hA
    (Tenc t ++ [1] ++ (N ++ [1])) (2 :: (gs P ++ (ge ⟨false, v, d, e, r⟩ ++ (gs Q ++ mt C))))
    (by simp [w20 hN]) (by simp)
  have h3 := swFlag (Tenc t ++ [1] ++ (N ++ [1]) ++ rl A) (gs P ++ (ge ⟨false, v, d, e, r⟩ ++ (gs Q ++ mt C)))
    (by simp [w20 hN]) (by simp)
  have h4 := gpass QGraceful.«SWm» (fun g => g.m = true) id hmk P hP
    (Tenc t ++ [1] ++ (N ++ [1]) ++ rl A ++ [3]) (ge ⟨false, v, d, e, r⟩ ++ (gs Q ++ mt C))
    (by simp [w20 hN]) (by simp)
  have h5 := swCell t v d e r (N ++ [1] ++ rl A ++ [3] ++ gs P) (gs Q ++ mt C)
    (by simp [W23.w hN]) (by simp)
  unfold SC
  simp only [mt_append, mt_cons, mt_rl]
  simp only [List.map_id, mk1, gs_append, gs_cons, List.append_assoc, List.cons_append,
    List.nil_append, cv_f, cv_t] at *
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- A row in the middle of a column: its marked groups, the group of this column, the rest. -/
abbrev Cut := List Gp × Gp × List Gp

/-- Before this column. -/
def un (b : Cut) : Row := (false, b.1 ++ b.2.1 :: b.2.2)

/-- After it. -/
def pr (b : Cut) : Row := (true, b.1 ++ mk1 b.2.1 :: b.2.2)

/-- A column's sum. -/
def csum (B : List Cut) : Int := (B.map fun b => dl b.2.1.d b.2.1.e).sum

theorem colPass (N : List Nat) (hN : W23 N) :
    ∀ B : List Cut, (∀ b ∈ B, (∀ g ∈ b.1, g.m = true) ∧ b.2.1.m = false) → ∀ A t, (∀ x ∈ A, x.1 = true) →
      LL.Reach (SC t N (A ++ B.map un)) (SC (t + csum B) N (A ++ B.map pr)) := by
  intro B
  induction B with
  | nil => intro _ A t _; simpa [csum] using LTM.Reach.refl LL _
  | cons b B ih =>
    intro hB A t hA
    obtain ⟨P, g, Q⟩ := b
    have hb := hB (P, g, Q) (by simp)
    have h1 := rowStep t N hN A hA P hb.1 g hb.2 Q (B.map un)
    have h2 := ih (fun x hx => hB x (by simp [hx])) (A ++ [(true, P ++ mk1 g :: Q)]) (t + dl g.d g.e)
      (by intro x hx; simp at hx; rcases hx with hx | rfl; exact hA x hx; rfl)
    simp only [List.map_cons, un, pr, csum, List.sum_cons, List.append_assoc, List.cons_append,
      List.nil_append] at *
    rw [show t + (dl g.d g.e + (B.map fun b => dl b.2.1.d b.2.1.e).sum) =
      t + dl g.d g.e + (B.map fun b => dl b.2.1.d b.2.1.e).sum by omega]
    exact h1.trans h2

/-- The next labeling, at the last row: the tally `T`, `n`'s cells, the rows above, the last row. -/
def NLc (T N : List Nat) (A : List Row) (x : Row) (C : List Row) : ZC :=
  hdR QGraceful.«NLf» (T ++ 1 :: (N ++ mt A ++ [1])) (cv x.1 :: (gs x.2 ++ mt C))

/-- A column done, balanced: the flags cleared. -/
theorem colOk (N : List Nat) (hN : W23 N) (A : List Row) (hA : ∀ x ∈ A, x.1 = true) (l : List Gp) :
    LL.Reach (SC 0 N (A ++ [(true, l)])) (SC 0 N ((A ++ [(true, l)]).map fun x => (false, x.2))) := by
  have h1 := swN [1] N (rl A ++ 3 :: gs l) (by simp) hN (by simp)
  have h2 := rskip QGraceful.«SWf» true (fun L X R hL hX hR => swRow L X R hL hX hR) A hA
    ([1] ++ (N ++ [1])) (3 :: gs l) (by simp [w20 hN]) (by simp)
  have h3 := chkOk N (rl A) (gs l) hN (by simp) (by simp)
  have h4 := rmap QGraceful.«CFf» (fun _ => false) (fun f L X R hL hX hR => cfRow f L X R hL hX hR) A
    (1 :: (N ++ [1])) (3 :: gs l) (by simp [w20 hN]) (by simp)
  have h5 := cfEnd true (N ++ [1] ++ rl (A.map fun x => (false, x.2))) (gs l) (by simp [W23.w hN]) (by simp)
  unfold SC
  simp only [List.map_append, List.map_cons, List.map_nil, mt_snoc]
  simp only [List.append_assoc, List.cons_append, List.nil_append, cv_t, cv_f] at *
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- A column done, unbalanced: to the next labeling. -/
theorem colFail (t : Int) (ht : t ≠ 0) (N : List Nat) (hN : W23 N) (A : List Row) (hA : ∀ x ∈ A, x.1 = true)
    (l : List Gp) : LL.Reach (SC t N (A ++ [(true, l)])) (NLc (Tenc t) N A (true, l) []) := by
  have h1 := swN (Tenc t ++ [1]) N (rl A ++ 3 :: gs l) (by simp) hN (by simp)
  have h2 := rskip QGraceful.«SWf» true (fun L X R hL hX hR => swRow L X R hL hX hR) A hA
    (Tenc t ++ [1] ++ (N ++ [1])) (3 :: gs l) (by simp [w20 hN]) (by simp)
  have h3 : LL.Reach (hdR QGraceful.«SWf» (Tenc t ++ [1] ++ (N ++ [1]) ++ rl A) (3 :: gs l))
      (NLc (Tenc t) N A (true, l) []) := by
    have e : Tenc t ++ [1] ++ (N ++ [1]) ++ rl A = Tenc t ++ 1 :: (N ++ mt A ++ [1]) := by
      have := mt_rl A []
      simp only [List.append_nil] at this
      simp only [List.append_assoc, List.cons_append, List.nil_append, this]
    rw [e]
    unfold NLc
    simp only [cv_t, mt_nil, List.append_nil]
    rcases t with (_ | k) | k
    · exact absurd rfl ht
    · exact chkFail true (List.replicate k 3) (N ++ mt A) (gs l) (by simp) (by simp [W23.w hN]) (by simp)
    · exact chkFail false (List.replicate k 2) (N ++ mt A) (gs l) (by simp) (by simp [W23.w hN]) (by simp)
  unfold SC
  rw [mt_snoc]
  simp only [List.append_assoc, List.cons_append, List.nil_append, cv_t] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)


/-! ## The sweep over the columns -/

/-- A missing group. -/
def dflt : Gp := ⟨false, false, false, false, false⟩

/-- A row with its first `c` groups marked. -/
def mk (c : Nat) (l : List Gp) : List Gp := (l.take c).map mk1 ++ l.drop c

/-- Column `c`'s sum. -/
def colsum (c : Nat) (rows : List (List Gp)) : Int :=
  (rows.map fun l => dl (l.getD c dflt).d (l.getD c dflt).e).sum

theorem getD_lt (l : List Gp) (c : Nat) (h : c < l.length) : l.getD c dflt = l[c] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

theorem mk_split (c : Nat) (l : List Gp) (h : c < l.length) :
    mk c l = (l.take c).map mk1 ++ l.getD c dflt :: l.drop (c + 1) := by
  rw [mk, List.drop_eq_getElem_cons h, getD_lt l c h]

theorem mk_split' (c : Nat) (l : List Gp) (h : c < l.length) :
    mk (c + 1) l = (l.take c).map mk1 ++ mk1 (l.getD c dflt) :: l.drop (c + 1) := by
  rw [mk, List.take_add_one, List.getElem?_eq_getElem h, getD_lt l c h]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
    List.singleton_append]

theorem mk_full (c : Nat) (l : List Gp) (h : l.length ≤ c) : mk c l = l.map mk1 := by
  rw [mk, List.take_of_length_le h, List.drop_of_length_le h, List.append_nil]

/-- The sweep's rows before column `c`. -/
def swRows (c : Nat) (rows : List (List Gp)) : List Row := rows.map fun l => (false, mk c l)

/-- Where a sweep that passes goes. -/
def qDN (x : Bool) : Nat := if x then QGraceful.«GRn» else QGraceful.«CLn»

/-- Every column balanced: mode `x`, rows `l0`, the others. -/
def DNc (x : Bool) (w : Nat) (l0 : List Gp) (rows : List (List Gp)) : ZC :=
  hdR (qDN x) [1, 3] (List.replicate w 3 ++ mt ((true, mk w l0) :: rows.map fun l => (false, mk w l)))

/-- A group's label, index and parent offset. -/
def pj (g : Gp) : Bool × Bool × Bool := (g.v, g.e, g.r)

/-- At the next labeling, with the labels, indices and parent offsets of `rows`. -/
def NLo (N : List Nat) (rows : List (List Gp)) (c : ZC) : Prop :=
  ∃ T A f l, W23 T ∧ c = NLc T N A (f, l) [] ∧ (A ++ [(f, l)]).map (fun x => x.2.map pj) = rows.map (·.map pj)

theorem mk_pj (c : Nat) (l : List Gp) : (mk c l).map pj = l.map pj := by
  rw [mk, List.map_append, List.map_map]
  have : pj ∘ mk1 = pj := rfl
  rw [this, ← List.map_append, List.take_append_drop]

theorem dn_end (x : Bool) (w : Nat) (l0 l1 : List Gp) (R : List (List Gp)) (h0 : l0.length = w) :
    LL.Reach (SC 0 (cv x :: List.replicate w 3) (swRows w (l0 :: l1 :: R))) (DNc x w l0 (l1 :: R)) := by
  have hm : ∀ g : Gp, g.m = true → ∀ L R, W0123 L → W0123 R →
      LL.Reach (hdR QGraceful.«SWm» L (ge g ++ R)) (hdR QGraceful.«SWm» (L ++ ge (id g)) R) := by
    intro g hg L R hL hR
    obtain ⟨m, v, d, e, r⟩ := g
    simp only at hg
    subst hg
    exact swMk v d e r L R hL hR
  have hfull : mk w l0 = l0.map mk1 := mk_full w l0 (by omega)
  obtain ⟨M, hM⟩ : ∃ M, M = mt (swRows w (l1 :: R)) := ⟨_, rfl⟩
  have h1 := swN ([] ++ [1]) (cv x :: List.replicate w 3) (2 :: (gs (mk w l0) ++ M)) (by simp) (by simp)
    (by simp [hM])
  have h2 := swFlag ([] ++ [1] ++ (cv x :: List.replicate w 3 ++ [1])) (gs (mk w l0) ++ M) (by simp) (by simp [hM])
  have h3 := gpass QGraceful.«SWm» (fun g => g.m = true) id hm (mk w l0)
    (by rw [hfull]; intro g hg; simp only [List.mem_map] at hg; obtain ⟨a, -, rfl⟩ := hg; rfl)
    ([] ++ [1] ++ (cv x :: List.replicate w 3 ++ [1]) ++ [3]) M (by simp) (by simp [hM])
  have hM' : M = 1 :: (2 :: (gs (mk w l1) ++ mt (swRows w R))) := by simp [hM, swRows]
  rw [hM'] at h3
  have h4 : LL.Reach (hdR QGraceful.«SWm» ([] ++ [1] ++ (cv x :: List.replicate w 3 ++ [1]) ++ [3] ++
      gs (List.map id (mk w l0))) (1 :: (2 :: (gs (mk w l1) ++ mt (swRows w R)))))
      (DNc x w l0 (l1 :: R)) := by
    unfold DNc
    cases x
    · have h := dn0 (3 :: gs (mk w l0)) (2 :: (gs (mk w l1) ++ mt (swRows w R))) w (by simp) (by simp)
      simp only [qDN, List.map_id, List.map_cons, mt_cons, swRows, List.append_assoc, List.cons_append,
        List.nil_append, cv_f, cv_t, Bool.false_eq_true, ite_false] at h ⊢
      exact h
    · have h := dn1 (3 :: gs (mk w l0)) (2 :: (gs (mk w l1) ++ mt (swRows w R))) w (by simp) (by simp)
      simp only [qDN, List.map_id, List.map_cons, mt_cons, swRows, List.append_assoc, List.cons_append,
        List.nil_append, cv_f, cv_t, ite_true] at h ⊢
      exact h
  unfold SC
  simp only [swRows, List.map_cons, mt_cons, cv_f, Tenc] at h1 h2 h3 h4 ⊢
  simp only [hM, swRows] at h1 h2
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.replicate_zero] at h1 h2 h3 h4 ⊢
  exact h1.trans (h2.trans (h3.trans h4))

/-- The sweep from column `c` on: every column balanced, or the next labeling. -/
theorem sweep (x : Bool) (w : Nat) (l0 l1 : List Gp) (R : List (List Gp))
    (hr : ∀ l ∈ l0 :: l1 :: R, l.length = w ∧ ∀ g ∈ l, g.m = false) :
    ∀ j c, c + j = w →
      ((∀ c', c ≤ c' → c' < w → colsum c' (l0 :: l1 :: R) = 0) →
        LL.Reach (SC 0 (cv x :: List.replicate w 3) (swRows c (l0 :: l1 :: R))) (DNc x w l0 (l1 :: R))) ∧
      ((∃ c', c ≤ c' ∧ c' < w ∧ colsum c' (l0 :: l1 :: R) ≠ 0) →
        ∃ y, NLo (cv x :: List.replicate w 3) (l0 :: l1 :: R) y ∧
          LL.Reach (SC 0 (cv x :: List.replicate w 3) (swRows c (l0 :: l1 :: R))) y) := by
  intro j
  induction j with
  | zero =>
    intro c hc
    simp only [Nat.add_zero] at hc
    subst hc
    refine ⟨fun _ => dn_end x c l0 l1 R (hr l0 (by simp)).1, ?_⟩
    rintro ⟨c', h1, h2, -⟩
    omega
  | succ j ih =>
    intro c hc
    have hN : W23 (cv x :: List.replicate w 3) := by simp
    obtain ⟨rows, hrows⟩ : ∃ rows, rows = l0 :: l1 :: R := ⟨_, rfl⟩
    rw [← hrows] at hr ⊢
    have hlt : ∀ l ∈ rows, c < l.length := fun l hl => by have := (hr l hl).1; omega
    let B : List Cut := rows.map fun l => ((l.take c).map mk1, l.getD c dflt, l.drop (c + 1))
    have hB : ∀ b ∈ B, (∀ g ∈ b.1, g.m = true) ∧ b.2.1.m = false := by
      intro b hb
      simp only [B, List.mem_map] at hb
      obtain ⟨l, hl, rfl⟩ := hb
      refine ⟨fun g hg => ?_, ?_⟩
      · simp only [List.mem_map] at hg
        obtain ⟨a, -, rfl⟩ := hg
        rfl
      · rw [getD_lt l c (hlt l hl)]
        exact (hr l hl).2 _ (List.getElem_mem _)
    have hun : B.map un = swRows c rows := by
      simp only [B, swRows, List.map_map]
      refine List.map_congr_left fun l hl => ?_
      simp only [Function.comp, un, mk_split c l (hlt l hl)]
    have hpr : B.map pr = rows.map fun l => (true, mk (c + 1) l) := by
      simp only [B, List.map_map]
      refine List.map_congr_left fun l hl => ?_
      simp only [Function.comp, pr, mk_split' c l (hlt l hl)]
    have hcs : csum B = colsum c rows := by
      simp only [csum, colsum, B, List.map_map]
      rfl
    have h1 := colPass (cv x :: List.replicate w 3) hN B hB [] 0 (by simp)
    rw [List.nil_append, List.nil_append, hun, hpr, hcs, Int.zero_add] at h1
    have hne : rows.map (fun l => (true, mk (c + 1) l)) ≠ [] := by simp [hrows]
    obtain ⟨hlast, hfl⟩ : (rows.map fun l => (true, mk (c + 1) l)).dropLast ++
        [(rows.map fun l => (true, mk (c + 1) l)).getLast hne] = rows.map (fun l => (true, mk (c + 1) l)) ∧
        ∀ y ∈ (rows.map fun l => (true, mk (c + 1) l)), y.1 = true :=
      ⟨List.dropLast_concat_getLast hne, by intro y hy; simp only [List.mem_map] at hy; obtain ⟨a, -, rfl⟩ := hy; rfl⟩
    generalize hA' : (rows.map fun l => (true, mk (c + 1) l)).dropLast = A' at hlast
    generalize hz : (rows.map fun l => (true, mk (c + 1) l)).getLast hne = z at hlast
    have hA : ∀ y ∈ A', y.1 = true := fun y hy => hfl y (by rw [← hlast]; simp [hy])
    have hzt : z = (true, z.2) := by
      have := hfl z (by rw [← hlast]; simp); exact Prod.ext this rfl
    have hok : colsum c rows = 0 →
        LL.Reach (SC 0 (cv x :: List.replicate w 3) (swRows c rows))
          (SC 0 (cv x :: List.replicate w 3) (swRows (c + 1) rows)) := by
      intro h0
      rw [h0] at h1
      have h2 := colOk (cv x :: List.replicate w 3) hN A' hA z.2
      rw [← hzt, hlast] at h2
      have e : (rows.map fun l => (true, mk (c + 1) l)).map (fun x => (false, x.2)) = swRows (c + 1) rows := by
        simp [swRows, List.map_map, Function.comp]
      rw [e] at h2
      exact h1.trans h2
    have hih := ih (c + 1) (by omega)
    rw [← hrows] at hih
    refine ⟨fun hall => (hok (hall c (Nat.le_refl _) (by omega))).trans
      (hih.1 fun c' h1' h2' => hall c' (by omega) h2'), ?_⟩
    rintro ⟨c', hc1, hc2, hc3⟩
    by_cases h0 : colsum c rows = 0
    · obtain ⟨y, hy, hr'⟩ := hih.2 ⟨c', by
        rcases Nat.eq_or_lt_of_le hc1 with rfl | h
        · exact absurd h0 hc3
        · omega, hc2, hc3⟩
      exact ⟨y, hy, (hok h0).trans hr'⟩
    · have h2 := colFail (colsum c rows) h0 (cv x :: List.replicate w 3) hN A' hA z.2
      rw [← hzt, hlast] at h2
      refine ⟨_, ⟨Tenc (colsum c rows), A', z.1, z.2, w2_Tenc _, rfl, ?_⟩, h1.trans h2⟩
      show (A' ++ [z]).map (fun x => x.2.map pj) = rows.map (·.map pj)
      rw [hlast, List.map_map]
      exact List.map_congr_left fun l _ => mk_pj (c + 1) l


/-! ## Rows from counts -/

/-- `F k, F (k + 1), …, F (k + n - 1)`. -/
def seg {α : Type} (F : Nat → α) : Nat → Nat → List α
  | _, 0 => []
  | k, n + 1 => F k :: seg F (k + 1) n

@[simp] theorem seg_zero {α : Type} (F : Nat → α) (k : Nat) : seg F k 0 = [] := rfl
theorem seg_succ {α : Type} (F : Nat → α) (k n : Nat) : seg F k (n + 1) = F k :: seg F (k + 1) n := rfl

theorem seg_add {α : Type} (F : Nat → α) (a : Nat) : ∀ k b, seg F k (a + b) = seg F k a ++ seg F (k + a) b := by
  induction a with
  | zero => intro k b; simp
  | succ a ih =>
    intro k b
    rw [show a + 1 + b = (a + b) + 1 by omega, seg_succ, seg_succ, ih, show k + 1 + a = k + (a + 1) by omega]
    rfl

theorem seg_snoc {α : Type} (F : Nat → α) (k n : Nat) : seg F k (n + 1) = seg F k n ++ [F (k + n)] := by
  rw [seg_add]; rfl

theorem seg_congr {α : Type} (F G : Nat → α) : ∀ n k, (∀ j, k ≤ j → j < k + n → F j = G j) →
    seg F k n = seg G k n := by
  intro n
  induction n with
  | zero => intro k _; rfl
  | succ n ih =>
    intro k h
    rw [seg_succ, seg_succ, h k (Nat.le_refl _) (by omega), ih (k + 1) fun j h1 h2 => h j (by omega) (by omega)]

theorem mem_seg {α : Type} (F : Nat → α) (x : α) : ∀ n k, x ∈ seg F k n → ∃ j, k ≤ j ∧ j < k + n ∧ F j = x := by
  intro n
  induction n with
  | zero => intro k h; simp at h
  | succ n ih =>
    intro k h
    rw [seg_succ, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨k, Nat.le_refl _, by omega, rfl⟩
    · obtain ⟨j, h1, h2, h3⟩ := ih (k + 1) h
      exact ⟨j, by omega, by omega, h3⟩

@[simp] theorem length_seg {α : Type} (F : Nat → α) : ∀ n k, (seg F k n).length = n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih => intro k; simp [seg_succ, ih]

/-- The group at column `k` of a row with `μ` marks, label `V`, difference `δ`, index `ε`, parent
offset `ρ`. -/
def grp (μ V δ ε ρ k : Nat) : Gp := ⟨decide (k < μ), decide (k < V), decide (k < δ), decide (k < ε), decide (k < ρ)⟩

/-- Its groups, columns `k` to `k + n - 1`. -/
def tg (μ V δ ε ρ k n : Nat) : List Gp := seg (grp μ V δ ε ρ) k n

/-- A row, split at column `c`. -/
theorem tg_split (μ V δ ε ρ w c : Nat) (hc : c < w) :
    tg μ V δ ε ρ 0 w = tg μ V δ ε ρ 0 c ++ grp μ V δ ε ρ c :: tg μ V δ ε ρ (c + 1) (w - c - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, w = c + (m + 1) := ⟨w - c - 1, by omega⟩
  unfold tg
  rw [seg_add, seg_succ, Nat.zero_add, show c + (m + 1) - c - 1 = m by omega]

theorem tg_mu (μ μ' V δ ε ρ k n : Nat) (h : ∀ j, k ≤ j → j < k + n → (j < μ ↔ j < μ')) :
    tg μ V δ ε ρ k n = tg μ' V δ ε ρ k n :=
  seg_congr _ _ n k fun j h1 h2 => by simp [grp, h j h1 h2]

theorem tg_delta (μ V δ δ' ε ρ k n : Nat) (h : ∀ j, k ≤ j → j < k + n → (j < δ ↔ j < δ')) :
    tg μ V δ ε ρ k n = tg μ V δ' ε ρ k n :=
  seg_congr _ _ n k fun j h1 h2 => by simp [grp, h j h1 h2]

theorem tg_marked (μ V δ ε ρ c : Nat) (hc : c ≤ μ) : ∀ g ∈ tg μ V δ ε ρ 0 c, g.m = true := by
  intro g hg
  obtain ⟨j, -, h2, rfl⟩ := mem_seg _ _ c 0 hg
  simp [grp]; omega

/-- A pass over marked groups, for a state that skips them. -/
theorem mpass (q : Nat) (hs : ∀ v d e r L R, W0123 L → W0123 R →
    LL.Reach (hdR q L (3 :: cv v :: cv d :: cv e :: cv r :: R)) (hdR q (L ++ [3, cv v, cv d, cv e, cv r]) R))
    (l : List Gp) (hl : ∀ g ∈ l, g.m = true) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR q L (gs l ++ R)) (hdR q (L ++ gs l) R) := by
  have := gpass q (fun g => g.m = true) id (fun g hg L R hL hR => by
    obtain ⟨m, v, d, e, r⟩ := g
    simp only at hg
    subst hg
    exact hs v d e r L R hL hR) l hl L R hL hR
  rwa [List.map_id] at this

/-- Skipping unflagged rows, for a state that does it. -/
theorem uskip (q : Nat) (hs : ∀ L X R, W0123 L → W23 X → W0123 R →
    LL.Reach (hdR q L (2 :: (X ++ 1 :: R))) (hdR q (L ++ 2 :: (X ++ [1])) R))
    (A : List Row) (hA : ∀ x ∈ A, x.1 = false) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR q L (rl A ++ R)) (hdR q (L ++ rl A) R) :=
  rskip q false hs A hA L R hL hR

/-! ## The differences -/

/-- The fixed data of the rows: labels, differences, parent offsets. -/
abbrev Fn := Nat → Nat

/-- Row `j` above the current one: unflagged, unmarked. -/
def abR (Vf Df ρf : Fn) (w j : Nat) : Row := (false, tg 0 (Vf j) (Df j) j (ρf j) 0 w)

theorem abR_flag (Vf Df ρf : Fn) (w : Nat) : ∀ n k, ∀ x ∈ seg (abR Vf Df ρf w) k n, x.1 = false := by
  intro n k x hx
  obtain ⟨j, -, -, rfl⟩ := mem_seg _ _ n k hx
  rfl

/-- The rows while row `i` (the row `ri`) is processed: `u` rows, then the row `top` (the upper flag),
`b` rows, row `i`, the rows `C`. -/
def rowsK (Vf Df ρf : Fn) (w u b : Nat) (top ri : Row) (C : List Row) : List Row :=
  seg (abR Vf Df ρf w) 0 u ++ top :: (seg (abR Vf Df ρf w) (u + 1) b ++ ri :: C)

/-- Walking: the upper flag at row `u`, `c` units of row `i`'s `r` spent. -/
def WKc (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b c : Nat) : ZC :=
  hdR QGraceful.«WK2» [1] (List.replicate n 3 ++ mt (rowsK Vf Df ρf w u b
    (true, tg 0 (Vf u) (Df u) u (ρf u) 0 w) (true, tg c V 0 i ρ 0 w) C))

theorem mt_mid (A : List Row) (x : Row) (B : List Row) :
    mt (A ++ x :: B) = 1 :: (rl A ++ cv x.1 :: (gs x.2 ++ mt B)) := by
  rw [mt_append, mt_cons, mt_rl]

theorem wkStep (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b c : Nat)
    (hc : c < ρ) (hcw : c < w) :
    LL.Reach (WKc n w Vf Df ρf V i ρ C (u + 1) b c) (WKc n w Vf Df ρf V i ρ C u (b + 1) (c + 1)) := by
  have hsp := tg_split c V 0 i ρ w c hcw
  have hsp' := tg_split (c + 1) V 0 i ρ w c hcw
  rw [tg_mu (c + 1) c V 0 i ρ 0 c (fun j _ h => by omega),
    tg_mu (c + 1) c V 0 i ρ (c + 1) (w - c - 1) (fun j h _ => by omega)] at hsp'
  obtain ⟨Gu, hGu⟩ : ∃ G, G = tg 0 (Vf u) (Df u) u (ρf u) 0 w := ⟨_, rfl⟩
  obtain ⟨Gu1, hGu1⟩ : ∃ G, G = tg 0 (Vf (u + 1)) (Df (u + 1)) (u + 1) (ρf (u + 1)) 0 w := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = tg c V 0 i ρ 0 c := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = tg c V 0 i ρ (c + 1) (w - c - 1) := ⟨_, rfl⟩
  have hPm : ∀ g ∈ P, g.m = true := hP ▸ tg_marked c V 0 i ρ c (Nat.le_refl _)
  obtain ⟨B, hB⟩ : ∃ B, B = seg (abR Vf Df ρf w) (u + 2) b := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = seg (abR Vf Df ρf w) 0 u := ⟨_, rfl⟩
  have hAf : ∀ x ∈ A, x.1 = false := hA ▸ abR_flag Vf Df ρf w u 0
  have hBf : ∀ x ∈ B, x.1 = false := hB ▸ abR_flag Vf Df ρf w b (u + 2)
  have hA1 : seg (abR Vf Df ρf w) 0 (u + 1) = A ++ [(false, Gu)] := by rw [seg_snoc, Nat.zero_add, hA, hGu]; rfl
  have hB1 : seg (abR Vf Df ρf w) (u + 1) (b + 1) = (false, Gu1) :: B := by rw [seg_succ, hB, hGu1]; rfl
  have hgc : grp c V 0 i ρ c = ⟨false, decide (c < V), false, decide (c < i), true⟩ := by
    simp [grp]; omega
  have hgc' : grp (c + 1) V 0 i ρ c = ⟨true, decide (c < V), false, decide (c < i), true⟩ := by
    simp [grp]; omega
  unfold WKc rowsK
  rw [hA1, hB1, ← hB, ← hA, ← hGu, ← hGu1, hsp, hsp', hgc, hgc', ← hP, ← hT]
  -- the walk to row `i`
  have h1 := wk2 (rl (A ++ [(false, Gu)]) ++ 3 :: (gs Gu1 ++ mt (B ++ (true, P ++
    ⟨false, decide (c < V), false, decide (c < i), true⟩ :: T) :: C))) n (by simp)
  have h2 := uskip QGraceful.«WKf» (fun L X R hL hX hR => wkSkip L X R hL hX hR) (A ++ [(false, Gu)])
    (by intro x hx; simp at hx; rcases hx with hx | rfl; exact hAf x hx; rfl)
    (1 :: (List.replicate n 3 ++ [1])) (3 :: (gs Gu1 ++ mt (B ++ (true, P ++
    ⟨false, decide (c < V), false, decide (c < i), true⟩ :: T) :: C))) (by simp) (by simp)
  have h3 := wkUp (1 :: (List.replicate n 3 ++ [1]) ++ rl (A ++ [(false, Gu)])) (gs Gu1)
    (rl B ++ 3 :: (gs (P ++ ⟨false, decide (c < V), false, decide (c < i), true⟩ :: T) ++ mt C))
    (by simp) (by simp) (by simp)
  have h4 := uskip QGraceful.«WKg» (fun L X R hL hX hR => wgSkip L X R hL hX hR) B hBf
    (1 :: (List.replicate n 3 ++ [1]) ++ rl (A ++ [(false, Gu)]) ++ 3 :: (gs Gu1 ++ [1]))
    (3 :: (gs (P ++ ⟨false, decide (c < V), false, decide (c < i), true⟩ :: T) ++ mt C)) (by simp) (by simp)
  have h5 := wkRow (1 :: (List.replicate n 3 ++ [1]) ++ rl (A ++ [(false, Gu)]) ++ 3 :: (gs Gu1 ++ [1]) ++ rl B)
    (gs (P ++ ⟨false, decide (c < V), false, decide (c < i), true⟩ :: T) ++ mt C) (by simp) (by simp)
  have h6 := mpass QGraceful.«WKm» wkMk P hPm
    (1 :: (List.replicate n 3 ++ [1]) ++ rl (A ++ [(false, Gu)]) ++ 3 :: (gs Gu1 ++ [1]) ++ rl B ++ [3])
    (ge ⟨false, decide (c < V), false, decide (c < i), true⟩ ++ gs T ++ mt C) (by simp) (by simp)
  have h7 := wkMove (decide (c < V)) false (decide (c < i))
    (List.replicate n 3 ++ [1] ++ rl (A ++ [(false, Gu)]) ++ 3 :: (gs Gu1 ++ [1]) ++ rl B ++ [3] ++ gs P)
    (gs T ++ mt C) (by simp) (by simp)
  -- the upper flag up a row
  have h8 := mv2 (rl A ++ 2 :: (gs Gu ++ 1 :: (3 :: (gs Gu1 ++ 1 :: (rl B ++ 3 :: (gs P ++
    3 :: cv (decide (c < V)) :: cv false :: cv (decide (c < i)) :: 3 :: (gs T ++ mt C))))))) n (by simp)
  have h9 := uskip QGraceful.«MVf» (fun L X R hL hX hR => mvSkip L X R hL hX hR) (A ++ [(false, Gu)])
    (by intro x hx; simp at hx; rcases hx with hx | rfl; exact hAf x hx; rfl)
    (1 :: (List.replicate n 3 ++ [1])) (3 :: (gs Gu1 ++ 1 :: (rl B ++ 3 :: (gs P ++
    3 :: cv (decide (c < V)) :: cv false :: cv (decide (c < i)) :: 3 :: (gs T ++ mt C)))))
    (by simp) (by simp)
  have h10 := mvHit false (List.replicate n 3 ++ mt A) (gs Gu) (gs Gu1 ++ 1 :: (rl B ++ 3 :: (gs P ++
    3 :: cv (decide (c < V)) :: cv false :: cv (decide (c < i)) :: 3 :: (gs T ++ mt C)))) (by simp) (by simp)
    (by simp)
  have e : 1 :: (List.replicate n 3 ++ [1]) ++ rl (A ++ [(false, Gu)]) =
      1 :: (List.replicate n 3 ++ mt A ++ 1 :: cv false :: (gs Gu ++ [1])) := by
    have := mt_rl A (2 :: (gs Gu ++ [1]))
    simp only [rl_append, rl_cons, rl_nil, List.append_assoc, List.cons_append, List.nil_append, cv_f] at this ⊢
    rw [this]
  rw [e] at h9
  simp only [mt_append, mt_cons, mt_rl, rl_append, rl_cons, rl_nil, gs_append, gs_cons, ge, List.append_assoc,
    List.cons_append, List.nil_append, cv_t, cv_f] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 ⊢
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans h10))))))))


/-- A group unmarked. -/
def unm (g : Gp) : Gp := ⟨false, g.v, g.d, g.e, g.r⟩

theorem tg_unm (μ V δ ε ρ : Nat) : ∀ n k, (tg μ V δ ε ρ k n).map unm = tg 0 V δ ε ρ k n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    simp only [tg] at ih ⊢
    rw [seg_succ, seg_succ, List.map_cons, ih]
    simp [unm, grp]

/-- The rows above row `i` while it is processed. -/
def above (Vf Df ρf : Fn) (w u b : Nat) (top : Row) : List Row :=
  seg (abR Vf Df ρf w) 0 u ++ top :: seg (abR Vf Df ρf w) (u + 1) b

theorem rowsK_above (Vf Df ρf : Fn) (w u b : Nat) (top ri : Row) (C : List Row) :
    rowsK Vf Df ρf w u b top ri C = above Vf Df ρf w u b top ++ ri :: C := by
  simp [rowsK, above]

/-- Walking to row `i`'s first unmarked group. -/
theorem wkWalk (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b c : Nat) (hcw : c ≤ w) :
    LL.Reach (WKc n w Vf Df ρf V i ρ C u b c)
      (hdR QGraceful.«WKm» (1 :: (List.replicate n 3 ++ mt (above Vf Df ρf w u b
        (true, tg 0 (Vf u) (Df u) u (ρf u) 0 w)) ++ 1 :: 3 :: gs (tg c V 0 i ρ 0 c)))
        (gs (tg c V 0 i ρ c (w - c)) ++ mt C)) := by
  obtain ⟨Gu, hGu⟩ : ∃ G, G = tg 0 (Vf u) (Df u) u (ρf u) 0 w := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P, P = tg c V 0 i ρ 0 c := ⟨_, rfl⟩
  obtain ⟨T, hT⟩ : ∃ T, T = tg c V 0 i ρ c (w - c) := ⟨_, rfl⟩
  have hsp : tg c V 0 i ρ 0 w = P ++ T := by
    rw [hP, hT]; unfold tg
    have := seg_add (grp c V 0 i ρ) c 0 (w - c)
    rw [Nat.zero_add, Nat.add_sub_cancel' hcw] at this; exact this
  have hPm : ∀ g ∈ P, g.m = true := hP ▸ tg_marked c V 0 i ρ c (Nat.le_refl _)
  obtain ⟨B, hB⟩ : ∃ B, B = seg (abR Vf Df ρf w) (u + 1) b := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = seg (abR Vf Df ρf w) 0 u := ⟨_, rfl⟩
  have hAf : ∀ x ∈ A, x.1 = false := hA ▸ abR_flag Vf Df ρf w u 0
  have hBf : ∀ x ∈ B, x.1 = false := hB ▸ abR_flag Vf Df ρf w b (u + 1)
  unfold WKc
  rw [rowsK_above]
  unfold above
  rw [← hA, ← hB, ← hGu, hsp, ← hP, ← hT]
  have h1 := wk2 (rl A ++ 3 :: (gs Gu ++ mt (B ++ (true, P ++ T) :: C))) n (by simp)
  have h2 := uskip QGraceful.«WKf» (fun L X R hL hX hR => wkSkip L X R hL hX hR) A hAf
    (1 :: (List.replicate n 3 ++ [1])) (3 :: (gs Gu ++ mt (B ++ (true, P ++ T) :: C))) (by simp) (by simp)
  have h3 := wkUp (1 :: (List.replicate n 3 ++ [1]) ++ rl A) (gs Gu) (rl B ++ 3 :: (gs (P ++ T) ++ mt C))
    (by simp) (by simp) (by simp)
  have h4 := uskip QGraceful.«WKg» (fun L X R hL hX hR => wgSkip L X R hL hX hR) B hBf
    (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ 3 :: (gs Gu ++ [1])) (3 :: (gs (P ++ T) ++ mt C)) (by simp) (by simp)
  have h5 := wkRow (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ 3 :: (gs Gu ++ [1]) ++ rl B)
    (gs (P ++ T) ++ mt C) (by simp) (by simp)
  have h6 := mpass QGraceful.«WKm» wkMk P hPm
    (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ 3 :: (gs Gu ++ [1]) ++ rl B ++ [3]) (gs T ++ mt C) (by simp) (by simp)
  simp only [mt_append, mt_cons, mt_rl, rl_append, rl_cons, gs_append, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, cv_t] at h1 h2 h3 h4 h5 h6 ⊢
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- Row `i`'s `r` spent: at its flag, the upper flag at row `u`. -/
def CMc (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b : Nat) : ZC :=
  hdR QGraceful.«CMf» (1 :: (List.replicate n 3 ++ mt (above Vf Df ρf w u b
    (true, tg 0 (Vf u) (Df u) u (ρf u) 0 w)) ++ [1])) (3 :: (gs (tg (min (ρ + 1) w) V 0 i ρ 0 w) ++ mt C))

theorem wkEnd (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b : Nat) (hρw : ρ ≤ w) :
    LL.Reach (WKc n w Vf Df ρf V i ρ C u b ρ) (CMc n w Vf Df ρf V i ρ C u b) := by
  have h1 := wkWalk n w Vf Df ρf V i ρ C u b ρ hρw
  refine h1.trans ?_
  unfold CMc
  obtain ⟨Y, hY⟩ : ∃ Y, Y = List.replicate n 3 ++ mt (above Vf Df ρf w u b (true, tg 0 (Vf u) (Df u) u (ρf u) 0 w)) :=
    ⟨_, rfl⟩
  rw [← hY, show 1 :: (Y ++ 1 :: 3 :: gs (tg ρ V 0 i ρ 0 ρ)) =
    (1 :: Y) ++ 1 :: 3 :: gs (tg ρ V 0 i ρ 0 ρ) from rfl]
  rcases Nat.lt_or_ge ρ w with hlt | hge
  · rw [show min (ρ + 1) w = ρ + 1 by omega]
    have hsp := tg_split (ρ + 1) V 0 i ρ w ρ hlt
    rw [tg_mu (ρ + 1) ρ V 0 i ρ 0 ρ (fun j _ h => by omega),
      tg_mu (ρ + 1) ρ V 0 i ρ (ρ + 1) (w - ρ - 1) (fun j h _ => by omega)] at hsp
    have hT : tg ρ V 0 i ρ ρ (w - ρ) = grp ρ V 0 i ρ ρ :: tg ρ V 0 i ρ (ρ + 1) (w - ρ - 1) := by
      unfold tg; rw [show w - ρ = (w - ρ - 1) + 1 by omega, seg_succ]; rfl
    rw [hsp, hT]
    have h := wkStop (decide (ρ < V)) false (decide (ρ < i)) (1 :: Y) (3 :: gs (tg ρ V 0 i ρ 0 ρ))
      (gs (tg ρ V 0 i ρ (ρ + 1) (w - ρ - 1)) ++ mt C) (by simp [hY]) (by simp) (by simp)
    simpa [grp, gs_append, gs_cons, ge] using h
  · obtain rfl : ρ = w := by omega
    rw [show min (ρ + 1) ρ = ρ by omega, show ρ - ρ = 0 by omega]
    simp only [tg, seg_zero, gs_nil, List.nil_append]
    cases C with
    | nil =>
      have h := wkFullB (1 :: Y) (3 :: gs (seg (grp ρ V 0 i ρ) 0 ρ)) (by simp [hY]) (by simp)
      simpa using h
    | cons x C =>
      have h := wkFullM (1 :: Y) (3 :: gs (seg (grp ρ V 0 i ρ) 0 ρ)) (cv x.1 :: (gs x.2 ++ mt C))
        (by simp [hY]) (by simp) (by simp)
      simpa using h

/-- Comparing: the parent (row `u`) and row `i` with `c` columns marked, `h` differences so far. -/
def HAc (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b c h : Nat) : ZC :=
  hdR QGraceful.«HA2» [1] (List.replicate n 3 ++ mt (above Vf Df ρf w u b
    (true, tg c (Vf u) (Df u) u (ρf u) 0 w) ++ (true, tg c V h i ρ 0 w) :: C))

theorem cmPhase (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b : Nat) :
    LL.Reach (CMc n w Vf Df ρf V i ρ C u b) (HAc n w Vf Df ρf V i ρ C u b 0 0) := by
  unfold CMc HAc
  obtain ⟨Y, hY⟩ : ∃ Y, Y = List.replicate n 3 ++ mt (above Vf Df ρf w u b (true, tg 0 (Vf u) (Df u) u (ρf u) 0 w)) :=
    ⟨_, rfl⟩
  rw [mt_append, ← List.append_assoc, ← hY]
  have h1 := cmF (1 :: (Y ++ [1])) (gs (tg (min (ρ + 1) w) V 0 i ρ 0 w) ++ mt C) (by simp [hY]) (by simp)
  have h2 := gpass QGraceful.«CMm» (fun _ => True) unm (fun g _ L R hL hR => by
    obtain ⟨m, v, d, e, r⟩ := g; exact cmG m v d e r L R hL hR) (tg (min (ρ + 1) w) V 0 i ρ 0 w)
    (fun _ _ => trivial) (1 :: (Y ++ [1]) ++ [3]) (mt C) (by simp [hY]) (by simp)
  rw [tg_unm] at h2
  refine h1.trans (h2.trans ?_)
  cases C with
  | nil =>
    have h := cmEndB (Y ++ [1] ++ [3] ++ gs (tg 0 V 0 i ρ 0 w)) (by simp [hY])
    simpa using h
  | cons x C =>
    have h := cmEndM (Y ++ [1] ++ [3] ++ gs (tg 0 V 0 i ρ 0 w)) (cv x.1 :: (gs x.2 ++ mt C)) (by simp [hY]) (by simp)
    simpa using h


def qHBf : Bool → Nat
  | false => QGraceful.«HBf0»
  | true => QGraceful.«HBf1»

def qHBm : Bool → Nat
  | false => QGraceful.«HBm0»
  | true => QGraceful.«HBm1»

theorem haCol (a : Bool) (L X R : List Nat) (hL : W0123 L) (hX : W23 X) (hR : W0123 R) :
    LL.Reach (hdR QGraceful.«HAm» L (2 :: cv a :: (X ++ 1 :: R))) (hdR (qHBf a) (L ++ 3 :: cv a :: (X ++ [1])) R) := by
  cases a
  · exact haCol0 L X R hL hX hR
  · exact haCol1 L X R hL hX hR

theorem hbSkip (a : Bool) (L X R : List Nat) (hL : W0123 L) (hX : W23 X) (hR : W0123 R) :
    LL.Reach (hdR (qHBf a) L (2 :: (X ++ 1 :: R))) (hdR (qHBf a) (L ++ 2 :: (X ++ [1])) R) := by
  cases a
  · exact hbSkip0 L X R hL hX hR
  · exact hbSkip1 L X R hL hX hR

theorem hbHit (a : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR (qHBf a) L (3 :: R)) (hdR (qHBm a) (L ++ [3]) R) := by
  cases a
  · exact hbHit0 L R hL hR
  · exact hbHit1 L R hL hR

theorem hbMk (a v d e r : Bool) (L R : List Nat) (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR (qHBm a) L (3 :: cv v :: cv d :: cv e :: cv r :: R))
      (hdR (qHBm a) (L ++ [3, cv v, cv d, cv e, cv r]) R) := by
  cases a
  · exact hbMk0 v d e r L R hL hR
  · exact hbMk1 v d e r L R hL hR

theorem hbSame (a : Bool) (Y R : List Nat) (hY : W123 Y) (hR : W0123 R) :
    LL.Reach (hdR (qHBm a) (1 :: Y) (2 :: cv a :: R)) (hdR QGraceful.«HA2» [1] (Y ++ 3 :: cv a :: R)) := by
  cases a
  · exact hbSame0 Y R hY hR
  · exact hbSame1 Y R hY hR

theorem hbDiff (a : Bool) (L W R : List Nat) (hL : W0123 L) (hW : W23 W) (hR : W0123 R) :
    LL.Reach (hdR (qHBm a) (L ++ 1 :: 3 :: W) (2 :: cv (!a) :: R))
      (hdR QGraceful.«DIm» (L ++ [1, 3]) (W ++ 3 :: cv (!a) :: R)) := by
  cases a
  · exact hbDiff0 L W R hL hW hR
  · exact hbDiff1 L W R hL hW hR

theorem tg_mark (μ V δ ε ρ w c : Nat) (hc : c < w) (hμ : μ = c) :
    tg (μ + 1) V δ ε ρ 0 w = tg μ V δ ε ρ 0 c ++ grp (μ + 1) V δ ε ρ c :: tg μ V δ ε ρ (c + 1) (w - c - 1) := by
  subst hμ
  rw [tg_split _ _ _ _ _ _ _ hc, tg_mu (μ + 1) μ V δ ε ρ 0 μ (fun j _ h => by omega),
    tg_mu (μ + 1) μ V δ ε ρ (μ + 1) (w - μ - 1) (fun j h _ => by omega)]

theorem tg_at (μ V δ ε ρ w c : Nat) (hc : c < w) :
    tg μ V δ ε ρ 0 w = tg μ V δ ε ρ 0 c ++ grp μ V δ ε ρ c :: tg μ V δ ε ρ (c + 1) (w - c - 1) :=
  tg_split _ _ _ _ _ _ _ hc

/-- Setting the next difference bit of a row and returning. -/
theorem diPass (μ V h ε ρ w : Nat) (Y R : List Nat) (hY : W123 Y) (hR : W0123 R) (hh : h < w) :
    LL.Reach (hdR QGraceful.«DIm» (1 :: Y) (gs (tg μ V h ε ρ 0 w) ++ R))
      (hdR QGraceful.«HA2» [1] (Y ++ gs (tg μ V (h + 1) ε ρ 0 w) ++ R)) := by
  rw [tg_at μ V h ε ρ w h hh, tg_at μ V (h + 1) ε ρ w h hh,
    tg_delta μ V (h + 1) h ε ρ 0 h (fun j _ hj => by omega),
    tg_delta μ V (h + 1) h ε ρ (h + 1) (w - h - 1) (fun j hj _ => by omega)]
  have hP : ∀ g ∈ tg μ V h ε ρ 0 h, g.d = true := by
    intro g hg; obtain ⟨j, -, h2, rfl⟩ := mem_seg _ _ h 0 hg; simp [grp]; omega
  have h1 := gpass QGraceful.«DIm» (fun g => g.d = true) id (fun g hg L R hL hR => by
    obtain ⟨m, v, d, e, r⟩ := g
    simp only at hg; subst hg
    simpa [ge] using diSkip m v e r L R hL hR) _ hP (1 :: Y)
    (gs (grp μ V h ε ρ h :: tg μ V h ε ρ (h + 1) (w - h - 1)) ++ R) (by simp [hY.w0]) (by simp [hR])
  have h2 := diSet (decide (h < μ)) (decide (h < V)) (Y ++ gs (tg μ V h ε ρ 0 h))
    (cv (decide (h < ε)) :: cv (decide (h < ρ)) :: (gs (tg μ V h ε ρ (h + 1) (w - h - 1)) ++ R))
    (by simp [hY]) (by simp [hR])
  simp only [List.map_id, gs_append, gs_cons, ge, grp, Nat.lt_irrefl, decide_false, cv_f,
    Nat.lt_add_one, decide_true, cv_t, List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
  exact h1.trans h2

/-- The common part of a column step: the parent's group `c` marked, at row `i`'s group `c`. -/
theorem haPre (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b c h : Nat) (hc : c < w) :
    LL.Reach (HAc n w Vf Df ρf V i ρ C u b c h)
      (hdR (qHBm (decide (c < Vf u))) (1 :: (List.replicate n 3 ++ mt (above Vf Df ρf w u b
        (true, tg (c + 1) (Vf u) (Df u) u (ρf u) 0 w)) ++ 1 :: 3 :: gs (tg c V h i ρ 0 c)))
        (ge (grp c V h i ρ c) ++ gs (tg c V h i ρ (c + 1) (w - c - 1)) ++ mt C)) := by
  obtain ⟨a, ha⟩ : ∃ a, a = decide (c < Vf u) := ⟨_, rfl⟩
  rw [← ha]
  unfold HAc above
  rw [tg_at c (Vf u) (Df u) u (ρf u) w c hc, tg_mark c (Vf u) (Df u) u (ρf u) w c hc rfl, tg_at c V h i ρ w c hc]
  obtain ⟨Pu, hPu⟩ : ∃ P, P = tg c (Vf u) (Df u) u (ρf u) 0 c := ⟨_, rfl⟩
  obtain ⟨Tu, hTu⟩ : ∃ P, P = tg c (Vf u) (Df u) u (ρf u) (c + 1) (w - c - 1) := ⟨_, rfl⟩
  obtain ⟨Pi, hPi⟩ : ∃ P, P = tg c V h i ρ 0 c := ⟨_, rfl⟩
  obtain ⟨Ti, hTi⟩ : ∃ P, P = tg c V h i ρ (c + 1) (w - c - 1) := ⟨_, rfl⟩
  have hPum : ∀ g ∈ Pu, g.m = true := hPu ▸ tg_marked c _ _ _ _ c (Nat.le_refl _)
  have hPim : ∀ g ∈ Pi, g.m = true := hPi ▸ tg_marked c _ _ _ _ c (Nat.le_refl _)
  obtain ⟨gi, hgi⟩ : ∃ g, g = grp c V h i ρ c := ⟨_, rfl⟩
  have hgu : grp c (Vf u) (Df u) u (ρf u) c = ⟨false, a, decide (c < Df u), decide (c < u), decide (c < ρf u)⟩ := by
    simp [grp, ha]
  have hgu' : grp (c + 1) (Vf u) (Df u) u (ρf u) c = ⟨true, a, decide (c < Df u), decide (c < u), decide (c < ρf u)⟩ := by
    simp [grp, ha]
  rw [← hPu, ← hTu, ← hPi, ← hTi, ← hgi, hgu, hgu']
  obtain ⟨B, hB⟩ : ∃ B, B = seg (abR Vf Df ρf w) (u + 1) b := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = seg (abR Vf Df ρf w) 0 u := ⟨_, rfl⟩
  have hAf : ∀ x ∈ A, x.1 = false := hA ▸ abR_flag Vf Df ρf w u 0
  have hBf : ∀ x ∈ B, x.1 = false := hB ▸ abR_flag Vf Df ρf w b (u + 1)
  rw [← hA, ← hB]
  obtain ⟨X, hX⟩ : ∃ X, X = [cv (decide (c < Df u)), cv (decide (c < u)), cv (decide (c < ρf u))] ++ gs Tu :=
    ⟨_, rfl⟩
  have hX2 : W23 X := by rw [hX]; simp
  have hX0 : W0123 X := w20 hX2
  have h1 := ha2 (rl A ++ 3 :: (gs Pu ++ 2 :: cv a :: (X ++ 1 :: (rl B ++ 3 :: (gs Pi ++ ge gi ++ gs Ti ++ mt C))))) n
    (by simp [hX0])
  have h2 := uskip QGraceful.«HAf» (fun L X R hL hX hR => haSkip L X R hL hX hR) A hAf
    (1 :: (List.replicate n 3 ++ [1])) (3 :: (gs Pu ++ 2 :: cv a :: (X ++ 1 :: (rl B ++ 3 :: (gs Pi ++ ge gi ++ gs Ti ++ mt C)))))
    (by simp [hX0]) (by simp [hX0])
  have h3 := haHit (1 :: (List.replicate n 3 ++ [1]) ++ rl A)
    (gs Pu ++ 2 :: cv a :: (X ++ 1 :: (rl B ++ 3 :: (gs Pi ++ ge gi ++ gs Ti ++ mt C)))) (by simp [hX0]) (by simp [hX0])
  have h4 := mpass QGraceful.«HAm» haMk Pu hPum (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3])
    (2 :: cv a :: (X ++ 1 :: (rl B ++ 3 :: (gs Pi ++ ge gi ++ gs Ti ++ mt C)))) (by simp [hX0]) (by simp [hX0])
  have h5 := haCol a (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ gs Pu) X
    (rl B ++ 3 :: (gs Pi ++ ge gi ++ gs Ti ++ mt C)) (by simp [hX0]) (by simp [hX]) (by simp [hX0])
  have h6 := uskip (qHBf a) (fun L X R hL hX hR => hbSkip a L X R hL hX hR) B hBf
    (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ gs Pu ++ 3 :: cv a :: (X ++ [1]))
    (3 :: (gs Pi ++ ge gi ++ gs Ti ++ mt C)) (by simp [hX0]) (by simp [hX0])
  have h7 := hbHit a (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ gs Pu ++ 3 :: cv a :: (X ++ [1]) ++ rl B)
    (gs Pi ++ ge gi ++ gs Ti ++ mt C) (by simp [hX0]) (by simp [hX0])
  have h8 := mpass (qHBm a) (hbMk a) Pi hPim
    (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3] ++ gs Pu ++ 3 :: cv a :: (X ++ [1]) ++ rl B ++ [3])
    (ge gi ++ gs Ti ++ mt C) (by simp [hX0]) (by simp [hX0])
  rw [hX] at h1 h2 h3 h4 h5 h6 h7 h8
  simp only [mt_append, mt_cons, mt_rl, rl_append, rl_cons, rl_nil, gs_append, gs_cons, ge, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, cv_t, cv_f] at h1 h2 h3 h4 h5 h6 h7 h8 ⊢
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans h8))))))


theorem haSame (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b c h : Nat) (hc : c < w)
    (hs : decide (c < V) = decide (c < Vf u)) :
    LL.Reach (HAc n w Vf Df ρf V i ρ C u b c h) (HAc n w Vf Df ρf V i ρ C u b (c + 1) h) := by
  refine (haPre n w Vf Df ρf V i ρ C u b c h hc).trans ?_
  unfold HAc
  rw [tg_mark c V h i ρ w c hc rfl]
  have := hbSame (decide (c < Vf u)) (List.replicate n 3 ++ mt (above Vf Df ρf w u b
      (true, tg (c + 1) (Vf u) (Df u) u (ρf u) 0 w)) ++ 1 :: 3 :: gs (tg c V h i ρ 0 c))
    (cv (decide (c < h)) :: cv (decide (c < i)) :: cv (decide (c < ρ)) :: (gs (tg c V h i ρ (c + 1) (w - c - 1)) ++ mt C))
    (by simp) (by simp)
  simp only [ge, grp, hs, Nat.lt_irrefl, decide_false, Nat.lt_add_one, decide_true, cv_f, cv_t, mt_append, mt_cons,
    gs_append, gs_cons, List.append_assoc, List.cons_append, List.nil_append] at this ⊢
  exact this

theorem haDiff (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b c h : Nat) (hc : c < w)
    (hh : h ≤ c) (hd : decide (c < V) ≠ decide (c < Vf u)) :
    LL.Reach (HAc n w Vf Df ρf V i ρ C u b c h) (HAc n w Vf Df ρf V i ρ C u b (c + 1) (h + 1)) := by
  have hv : decide (c < V) = !decide (c < Vf u) := by
    revert hd; cases decide (c < V) <;> cases decide (c < Vf u) <;> decide
  refine (haPre n w Vf Df ρf V i ρ C u b c h hc).trans ?_
  obtain ⟨Y, hY⟩ : ∃ Y, Y = List.replicate n 3 ++ mt (above Vf Df ρf w u b
      (true, tg (c + 1) (Vf u) (Df u) u (ρf u) 0 w)) := ⟨_, rfl⟩
  unfold HAc
  rw [mt_append, ← List.append_assoc, ← hY]
  have h1 := hbDiff (decide (c < Vf u)) (1 :: Y) (gs (tg c V h i ρ 0 c))
    (cv (decide (c < h)) :: cv (decide (c < i)) :: cv (decide (c < ρ)) :: (gs (tg c V h i ρ (c + 1) (w - c - 1)) ++ mt C))
    (by simp [hY]) (by simp) (by simp)
  have h2 := diPass (c + 1) V h i ρ w (Y ++ [1, 3]) (mt C) (by simp [hY]) (by simp) (by omega)
  rw [tg_mark c V h i ρ w c hc rfl] at h2
  simp only [ge, grp, hv, Nat.lt_irrefl, decide_false, Nat.lt_add_one, decide_true, cv_f, cv_t, mt_append, mt_cons,
    gs_append, gs_cons, List.append_assoc, List.cons_append, List.nil_append] at h1 h2 ⊢
  exact h1.trans h2

/-- The number of columns `< c` where two thermometers differ. -/
def ham (c a b : Nat) : Nat := min c (max a b) - min c (min a b)

theorem haLoop (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b : Nat) :
    ∀ c, c ≤ w → LL.Reach (HAc n w Vf Df ρf V i ρ C u b 0 0) (HAc n w Vf Df ρf V i ρ C u b c (ham c V (Vf u))) := by
  intro c
  induction c with
  | zero => intro _; simpa [ham] using LTM.Reach.refl LL _
  | succ c ih =>
    intro hc
    refine (ih (by omega)).trans ?_
    by_cases h1 : c < V <;> by_cases h2 : c < Vf u
    · rw [show ham (c + 1) V (Vf u) = ham c V (Vf u) by unfold ham; omega]
      exact haSame n w Vf Df ρf V i ρ C u b c _ (by omega) (by simp [h1, h2])
    · rw [show ham (c + 1) V (Vf u) = ham c V (Vf u) + 1 by unfold ham; omega]
      exact haDiff n w Vf Df ρf V i ρ C u b c _ (by omega) (by unfold ham; omega) (by simp [h1, h2])
    · rw [show ham (c + 1) V (Vf u) = ham c V (Vf u) + 1 by unfold ham; omega]
      exact haDiff n w Vf Df ρf V i ρ C u b c _ (by omega) (by unfold ham; omega) (by simp [h1, h2])
    · rw [show ham (c + 1) V (Vf u) = ham c V (Vf u) by unfold ham; omega]
      exact haSame n w Vf Df ρf V i ρ C u b c _ (by omega) (by simp [h1, h2])


/-- All columns compared: both rows unflagged and unmarked, the head back at row `i`'s end. -/
theorem fnPhase (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (u b h : Nat) :
    LL.Reach (HAc n w Vf Df ρf V i ρ C u b w h)
      (hdR QGraceful.«FQm» (1 :: (List.replicate n 3 ++ mt (above Vf Df ρf w u b (abR Vf Df ρf w u) ++
        [(false, tg 0 V h i ρ 0 w)]))) (mt C)) := by
  unfold HAc above
  obtain ⟨Gu, hGu⟩ : ∃ G, G = tg w (Vf u) (Df u) u (ρf u) 0 w := ⟨_, rfl⟩
  obtain ⟨Gi, hGi⟩ : ∃ G, G = tg w V h i ρ 0 w := ⟨_, rfl⟩
  have hGum : ∀ g ∈ Gu, g.m = true := hGu ▸ tg_marked w _ _ _ _ w (Nat.le_refl _)
  have e1 : Gu.map unm = tg 0 (Vf u) (Df u) u (ρf u) 0 w := by rw [hGu, tg_unm]
  have e2 : Gi.map unm = tg 0 V h i ρ 0 w := by rw [hGi, tg_unm]
  rw [show abR Vf Df ρf w u = (false, tg 0 (Vf u) (Df u) u (ρf u) 0 w) from rfl, ← hGu, ← hGi, ← e1, ← e2]
  obtain ⟨B, hB⟩ : ∃ B, B = seg (abR Vf Df ρf w) (u + 1) b := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = seg (abR Vf Df ρf w) 0 u := ⟨_, rfl⟩
  have hAf : ∀ x ∈ A, x.1 = false := hA ▸ abR_flag Vf Df ρf w u 0
  have hBf : ∀ x ∈ B, x.1 = false := hB ▸ abR_flag Vf Df ρf w b (u + 1)
  rw [← hA, ← hB]
  have h1 := ha2 (rl A ++ 3 :: (gs Gu ++ 1 :: (rl B ++ 3 :: (gs Gi ++ mt C)))) n (by simp)
  have h2 := uskip QGraceful.«HAf» (fun L X R hL hX hR => haSkip L X R hL hX hR) A hAf
    (1 :: (List.replicate n 3 ++ [1])) (3 :: (gs Gu ++ 1 :: (rl B ++ 3 :: (gs Gi ++ mt C)))) (by simp) (by simp)
  have h3 := haHit (1 :: (List.replicate n 3 ++ [1]) ++ rl A) (gs Gu ++ 1 :: (rl B ++ 3 :: (gs Gi ++ mt C)))
    (by simp) (by simp)
  have h4 := mpass QGraceful.«HAm» haMk Gu hGum (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [3])
    (1 :: (rl B ++ 3 :: (gs Gi ++ mt C))) (by simp) (by simp)
  have h5 := haDone (List.replicate n 3 ++ [1] ++ rl A ++ [3] ++ gs Gu) (rl B ++ 3 :: (gs Gi ++ mt C))
    (by simp) (by simp)
  have h6 := fn2 (rl A ++ 3 :: (gs Gu ++ 1 :: (rl B ++ 3 :: (gs Gi ++ mt C)))) n (by simp)
  have h7 := uskip QGraceful.«FNf» (fun L X R hL hX hR => fnSkip L X R hL hX hR) A hAf
    (1 :: (List.replicate n 3 ++ [1])) (3 :: (gs Gu ++ 1 :: (rl B ++ 3 :: (gs Gi ++ mt C)))) (by simp) (by simp)
  have h8 := fnHit (1 :: (List.replicate n 3 ++ [1]) ++ rl A) (gs Gu ++ 1 :: (rl B ++ 3 :: (gs Gi ++ mt C)))
    (by simp) (by simp)
  have h9 := gpass QGraceful.«FPm» (fun _ => True) unm (fun g _ L R hL hR => by
    obtain ⟨m, v, d, e, r⟩ := g; exact fpG m v d e r L R hL hR) Gu (fun _ _ => trivial)
    (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2]) (1 :: (rl B ++ 3 :: (gs Gi ++ mt C))) (by simp) (by simp)
  have h10 := fpEnd (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++ gs (Gu.map unm))
    (rl B ++ 3 :: (gs Gi ++ mt C)) (by simp) (by simp)
  have h11 := uskip QGraceful.«FNg» (fun L X R hL hX hR => fgSkip L X R hL hX hR) B hBf
    (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++ gs (Gu.map unm) ++ [1]) (3 :: (gs Gi ++ mt C))
    (by simp) (by simp)
  have h12 := fgHit (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++ gs (Gu.map unm) ++ [1] ++ rl B)
    (gs Gi ++ mt C) (by simp) (by simp)
  have h13 := gpass QGraceful.«FQm» (fun _ => True) unm (fun g _ L R hL hR => by
    obtain ⟨m, v, d, e, r⟩ := g; exact fqG m v d e r L R hL hR) Gi (fun _ _ => trivial)
    (1 :: (List.replicate n 3 ++ [1]) ++ rl A ++ [2] ++ gs (Gu.map unm) ++ [1] ++ rl B ++ [2]) (mt C)
    (by simp) (by simp)
  simp only [mt_append, mt_cons, mt_rl, mt_nil, rl_append, rl_cons, rl_nil, gs_append, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil, cv_t, cv_f] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 ⊢
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans (h9.trans
    (h10.trans (h11.trans (h12.trans h13)))))))))))


theorem wkLoop (n w : Nat) (Vf Df ρf : Fn) (V i ρ : Nat) (C : List Row) (hρw : ρ ≤ w) :
    ∀ k u, u + k + 1 = i → k + 1 ≤ ρ →
      LL.Reach (WKc n w Vf Df ρf V i ρ C (i - 1) 0 1) (WKc n w Vf Df ρf V i ρ C u k (k + 1)) := by
  intro k
  induction k with
  | zero => intro u hu _; obtain rfl : u = i - 1 := by omega
            exact LTM.Reach.refl LL _
  | succ k ih =>
    intro u hu hk
    exact (ih (u + 1) (by omega) (by omega)).trans (wkStep n w Vf Df ρf V i ρ C u k (k + 1) (by omega) (by omega))

/-- At row `i`'s flag, the rows above it done. -/
def DLc (n w : Nat) (Vf D ρf : Fn) (i : Nat) (C : List Row) : ZC :=
  hdR QGraceful.«DLa» (1 :: (List.replicate n 3 ++ mt (seg (abR Vf D ρf w) 0 i) ++ [1]))
    (cv false :: (gs (tg 0 (Vf i) 0 i (ρf i) 0 w) ++ mt C))

/-- Row `i` done. -/
def FQc (n w : Nat) (Vf D ρf : Fn) (i : Nat) (C : List Row) : ZC :=
  hdR QGraceful.«FQm» (1 :: (List.replicate n 3 ++ mt (seg (abR Vf D ρf w) 0 (i + 1)))) (mt C)

theorem dlStep (n w : Nat) (Vf D ρf : Fn) (i : Nat) (C : List Row) (hi : 1 ≤ i) (hiw : i ≤ w)
    (hρ1 : 1 ≤ ρf i) (hρi : ρf i ≤ i) (hD : D i = ham w (Vf i) (Vf (i - ρf i))) :
    LL.Reach (DLc n w Vf D ρf i C) (FQc n w Vf D ρf i C) := by
  have h1 : LL.Reach (DLc n w Vf D ρf i C) (WKc n w Vf D ρf (Vf i) i (ρf i) C (i - 1) 0 1) := by
    unfold DLc WKc rowsK
    obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
    rw [seg_snoc, Nat.zero_add, show j + 1 - 1 = j from rfl, seg_zero, List.nil_append,
      tg_at 0 (Vf (j + 1)) 0 (j + 1) (ρf (j + 1)) w 0 (by omega)]
    have hm := tg_mark 0 (Vf (j + 1)) 0 (j + 1) (ρf (j + 1)) w 0 (by omega) rfl
    simp only [Nat.zero_add] at hm
    rw [hm]
    have := dlStart (List.replicate n 3 ++ mt (seg (abR Vf D ρf w) 0 j)) (gs (tg 0 (Vf j) (D j) j (ρf j) 0 w))
      (cv (decide (0 < Vf (j + 1))) :: cv false :: cv (decide (0 < j + 1)) :: cv (decide (0 < ρf (j + 1))) ::
        (gs (tg 0 (Vf (j + 1)) 0 (j + 1) (ρf (j + 1)) 1 (w - 0 - 1)) ++ mt C)) (by simp) (by simp) (by simp)
    simp only [abR, mt_append, mt_cons, mt_rl, mt_nil, gs_append, gs_cons, ge, grp, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil, cv_t, cv_f, Nat.lt_irrefl, decide_false,
      Nat.zero_lt_one, decide_true, tg, seg_zero] at this ⊢
    exact this
  have h2 := wkLoop n w Vf D ρf (Vf i) i (ρf i) C (by omega) (ρf i - 1) (i - ρf i) (by omega) (by omega)
  rw [show ρf i - 1 + 1 = ρf i by omega] at h2
  have h3 := wkEnd n w Vf D ρf (Vf i) i (ρf i) C (i - ρf i) (ρf i - 1) (by omega)
  have h4 := cmPhase n w Vf D ρf (Vf i) i (ρf i) C (i - ρf i) (ρf i - 1)
  have h5 := haLoop n w Vf D ρf (Vf i) i (ρf i) C (i - ρf i) (ρf i - 1) w (Nat.le_refl _)
  have h6 := fnPhase n w Vf D ρf (Vf i) i (ρf i) C (i - ρf i) (ρf i - 1) (ham w (Vf i) (Vf (i - ρf i)))
  refine h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans ?_)))))
  have e : above Vf D ρf w (i - ρf i) (ρf i - 1) (abR Vf D ρf w (i - ρf i)) ++
      [(false, tg 0 (Vf i) (ham w (Vf i) (Vf (i - ρf i))) i (ρf i) 0 w)] = seg (abR Vf D ρf w) 0 (i + 1) := by
    rw [seg_snoc, Nat.zero_add, show i = (i - ρf i) + ((ρf i - 1) + 1) by omega, seg_add, seg_succ, Nat.zero_add,
      ← show i = (i - ρf i) + ((ρf i - 1) + 1) by omega]
    simp [above, abR, hD]
  rw [e]
  exact LTM.Reach.refl LL _


/-! ## Clearing a labeling's marks, flags and differences, then the differences row by row -/

/-- A group cleared for the differences. -/
def clG' (g : Gp) : Gp := ⟨false, g.v, false, g.e, g.r⟩

theorem mk_cl (c : Nat) (l : List Gp) : (mk c l).map clG' = l.map clG' := by
  rw [mk, List.map_append, List.map_map]
  have : clG' ∘ mk1 = clG' := rfl
  rw [this, ← List.map_append, List.take_append_drop]

theorem clPhase (w : Nat) (l0 l1 : List Gp) (R : List (List Gp)) :
    LL.Reach (DNc false w l0 (l1 :: R))
      (hdR QGraceful.«DLa» (1 :: (List.replicate (w + 1) 3 ++ 1 :: 2 :: (gs (l0.map clG') ++ [1])))
        (2 :: (gs (l1.map clG') ++ mt (R.map fun l => (false, l.map clG'))))) := by
  obtain ⟨B, z, hBz⟩ : ∃ B z, l1 :: R = B ++ [z] :=
    ⟨(l1 :: R).dropLast, (l1 :: R).getLast (by simp), (List.dropLast_concat_getLast (by simp)).symm⟩
  have key : 2 :: (gs (l1.map clG') ++ mt (R.map fun l => (false, l.map clG'))) =
      rl (B.map fun l => (false, l.map clG')) ++ 2 :: gs (z.map clG') := by
    have e1 : mt ((l1 :: R).map fun l => (false, l.map clG')) =
        1 :: (2 :: (gs (l1.map clG') ++ mt (R.map fun l => (false, l.map clG')))) := by simp
    rw [hBz, List.map_append, List.map_singleton, mt_snoc] at e1
    exact (List.cons.inj e1).2.symm
  rw [key]
  unfold DNc qDN
  simp only [Bool.false_eq_true, ite_false]
  rw [hBz, List.map_append, List.map_singleton, ← List.cons_append, mt_snoc]
  obtain ⟨A, hA⟩ : ∃ A, A = (true, mk w l0) :: B.map fun l => (false, mk w l) := ⟨_, rfl⟩
  rw [← hA]
  have h1 := clN [1, 3] (rl A ++ cv false :: gs (mk w z)) w (by simp) (by simp)
  have h2 := rpass QGraceful.«CLf» QGraceful.«CLm» (fun _ => True) clG' (fun _ => false)
    (fun f L R hL hR => clF f L R hL hR)
    (fun g _ L R hL hR => by obtain ⟨m, v, d, e, r⟩ := g; exact clG m v d e r L R hL hR)
    (fun L R hL hR => clM L R hL hR) A (fun _ _ _ _ => trivial) ([1, 3] ++ (List.replicate w 3 ++ [1]))
    (2 :: gs (mk w z)) (by simp) (by simp)
  have h3 := clF false ([1, 3] ++ (List.replicate w 3 ++ [1]) ++ rl (A.map fun x => (false, x.2.map clG')))
    (gs (mk w z)) (by simp) (by simp)
  have h4 := gpass QGraceful.«CLm» (fun _ => True) clG'
    (fun g _ L R hL hR => by obtain ⟨m, v, d, e, r⟩ := g; exact clG m v d e r L R hL hR) (mk w z)
    (fun _ _ => trivial) ([1, 3] ++ (List.replicate w 3 ++ [1]) ++ rl (A.map fun x => (false, x.2.map clG')) ++ [2])
    [] (by simp) (by simp)
  have h5 := clEnd (gs (l0.map clG')) (rl (B.map fun l => (false, l.map clG')) ++ 2 :: gs (z.map clG')) (w + 1)
    (by simp) (by simp)
  rw [hA] at h1 h2 h3 h4 ⊢
  simp only [List.map_cons, List.map_map, Function.comp_def, mk_cl, rl_cons, cv_t, cv_f, List.replicate_succ,
    List.append_assoc, List.cons_append, List.nil_append, List.append_nil] at h1 h2 h3 h4 h5 ⊢
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))


/-- Rows `0, …, w` with differences `D`, the mode-1 sweep about to start. -/
theorem dlLoop (w : Nat) (Vf D ρf : Fn)
    (hρ : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j)
    (hD : ∀ j, 1 ≤ j → j ≤ w → D j = ham w (Vf j) (Vf (j - ρf j))) :
    ∀ m i, i + m = w → 1 ≤ i →
      LL.Reach (DLc (w + 1) w Vf D ρf i (seg (abR Vf (fun _ => 0) ρf w) (i + 1) m))
        (hdR QGraceful.«SWn» [1] (List.replicate (w + 1) 3 ++ mt (seg (abR Vf D ρf w) 0 (w + 1)))) := by
  intro m
  induction m with
  | zero =>
    intro i hi h1
    obtain rfl : i = w := by omega
    have := dlStep (i + 1) i Vf D ρf i [] h1 (Nat.le_refl _) (hρ i h1 (Nat.le_refl _)).1
      (hρ i h1 (Nat.le_refl _)).2 (hD i h1 (Nat.le_refl _))
    refine this.trans ?_
    unfold FQc
    exact fqEnd _ (by simp)
  | succ m ih =>
    intro i hi h1
    have := dlStep (w + 1) w Vf D ρf i (seg (abR Vf (fun _ => 0) ρf w) (i + 1) (m + 1)) h1 (by omega)
      (hρ i h1 (by omega)).1 (hρ i h1 (by omega)).2 (hD i h1 (by omega))
    refine this.trans ?_
    refine LTM.Reach.trans ?_ (ih (i + 1) (by omega) (by omega))
    unfold FQc DLc
    rw [seg_succ (abR Vf (fun _ => 0) ρf w) (i + 1) m]
    have := fqNext (1 :: (List.replicate (w + 1) 3 ++ mt (seg (abR Vf D ρf w) 0 (i + 1))))
      (cv false :: (gs (tg 0 (Vf (i + 1)) 0 (i + 1) (ρf (i + 1)) 0 w) ++ mt (seg (abR Vf (fun _ => 0) ρf w) (i + 1 + 1) m)))
      (by simp) (by simp)
    simpa [abR] using this


/-! ## The next labeling -/

/-- Row `l` holds `v = V`, `e = ε`, `r = ρ` (thermometers of width `w`); its marks and `d` anything. -/
def RowP (w V ε ρ : Nat) (l : List Gp) : Prop :=
  l.length = w ∧ ∀ i (h : i < l.length), pj l[i] = (decide (i < V), decide (i < ε), decide (i < ρ))

theorem RowP.v {w V ε ρ : Nat} {l : List Gp} (h : RowP w V ε ρ l) (i : Nat) (hi : i < l.length) :
    (l[i]).v = decide (i < V) := by
  have := h.2 i hi; simp only [pj, Prod.mk.injEq] at this; exact this.1

theorem RowP.e {w V ε ρ : Nat} {l : List Gp} (h : RowP w V ε ρ l) (i : Nat) (hi : i < l.length) :
    (l[i]).e = decide (i < ε) := by
  have := h.2 i hi; simp only [pj, Prod.mk.injEq] at this; exact this.2.1

theorem RowP.r {w V ε ρ : Nat} {l : List Gp} (h : RowP w V ε ρ l) (i : Nat) (hi : i < l.length) :
    (l[i]).r = decide (i < ρ) := by
  have := h.2 i hi; simp only [pj, Prod.mk.injEq] at this; exact this.2.2

/-- Passing the first `k` groups of `l`, each with `P`. -/
theorem takePass (q : Nat) (P : Gp → Prop)
    (hs : ∀ g, P g → ∀ L R, W0123 L → W0123 R → LL.Reach (hdR q L (ge g ++ R)) (hdR q (L ++ ge g) R))
    (l : List Gp) (k : Nat) (hk : ∀ i (h : i < l.length), i < k → P l[i]) (L R : List Nat)
    (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR q L (gs (l.take k) ++ R)) (hdR q (L ++ gs (l.take k)) R) := by
  have := gpass q P id (fun g hg L R hL hR => hs g hg L R hL hR) (l.take k) (fun g hg => by
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
    rw [List.getElem_take]
    simp only [List.length_take] at hi
    exact hk i _ (by omega)) L R hL hR
  simpa using this

theorem split_at (l : List Gp) (k : Nat) (hk : k < l.length) : l = l.take k ++ l[k] :: l.drop (k + 1) := by
  rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]

/-- `v` one more in a row that is not full: the next candidate. -/
theorem nlRowInc (w V ε ρ : Nat) (f : Bool) (l : List Gp) (hl : RowP w V ε ρ l) (hV : V < w)
    (T Y R : List Nat) (hT : W23 T) (hY : W123 Y) (hR : W0123 R) :
    ∃ l', RowP w (V + 1) ε ρ l' ∧
      LL.Reach (hdR QGraceful.«NLf» (T ++ 1 :: Y) (cv f :: (gs l ++ R)))
        (hdR QGraceful.«CAn» [1] (Y ++ cv f :: (gs l' ++ R))) := by
  have hVl : V < l.length := by rw [hl.1]; exact hV
  obtain ⟨g, hg⟩ : ∃ g, g = l[V] := ⟨_, rfl⟩
  have hv : g.v = false := by rw [hg, hl.v V hVl]; simp
  refine ⟨l.set V ⟨g.m, true, g.d, g.e, g.r⟩, ⟨by simp [hl.1], fun i hi => ?_⟩, ?_⟩
  · rw [List.getElem_set]
    by_cases hiV : V = i
    · subst hiV
      rw [if_pos rfl]
      simp only [pj, hg, hl.e V hVl, hl.r V hVl, Nat.lt_add_one, decide_true]
    · rw [if_neg hiV, hl.2 i (by simpa using hi)]
      simp only [Prod.mk.injEq, and_true]
      by_cases h : i < V
      · simp [h, show i < V + 1 by omega]
      · simp [h, show ¬ i < V + 1 by omega]
  · rw [List.set_eq_take_append_cons_drop, if_pos hVl]
    obtain ⟨P, hP⟩ : ∃ P, P = l.take V := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = l.drop (V + 1) := ⟨_, rfl⟩
    have hsp : l = P ++ g :: Q := by rw [hP, hQ, hg]; exact split_at l V hVl
    have h2 := takePass QGraceful.«NLm» (fun g => g.v = true) (fun g hg L R hL hR => by
        obtain ⟨m, v, d, e, r⟩ := g; simp only at hg; subst hg; exact nlSkip m d e r L R hL hR)
      l V (fun i h hi => by show (l[i]).v = true; rw [hl.v i h]; simp [hi]) (T ++ 1 :: Y ++ [cv f]) (ge g ++ gs Q ++ R)
      (by simp [hT.w.w0, hY.w0]) (by simp [hR])
    rw [← hP] at h2
    rw [← hP, ← hQ, hsp]
    have h1 := nlF f (T ++ 1 :: Y) (gs (P ++ g :: Q) ++ R) (by simp [hT.w.w0, hY.w0]) (by simp [hR])
    have h3 := nlInc g.m T (Y ++ cv f :: gs P) (cv g.d :: cv g.e :: cv g.r :: (gs Q ++ R)) hT (by simp [hY]) (by simp [hR])
    rw [hdR_rep0] at h3
    obtain ⟨m, v, d, e, r⟩ := g
    simp only at hv; subst hv
    simp only [ge, gs_append, gs_cons, cv_t, cv_f, List.append_assoc, List.cons_append, List.nil_append] at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)


/-- A group with `v := 0`. -/
def zv (g : Gp) : Gp := ⟨g.m, false, g.d, g.e, g.r⟩

theorem RowP.zv {w V ε ρ : Nat} {l : List Gp} (h : RowP w V ε ρ l) : RowP w 0 ε ρ (l.map zv) := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  have hi' : i < l.length := by simpa using hi
  simp only [List.getElem_map]
  show (false, (l[i]).e, (l[i]).r) = _
  rw [h.e i (by simpa using hi), h.r i (by simpa using hi)]
  simp

/-- Through a full row (`v = w`) to the first group's `e`. -/
theorem nlFull (w ε ρ : Nat) (f : Bool) (l : List Gp) (hl : RowP w w ε ρ l) (L : List Nat) (C : List Row)
    (hL : W0123 L) :
    LL.Reach (hdR QGraceful.«NLf» (L ++ [1]) (cv f :: (gs l ++ mt C)))
      (hdR QGraceful.«NZ0m» (L ++ [1, cv f]) (gs l ++ mt C)) := by
  have h1 := nlF f (L ++ [1]) (gs l ++ mt C) (by simp [hL]) (by simp)
  have h2 := takePass QGraceful.«NLm» (fun g => g.v = true) (fun g hg L R hL hR => by
      obtain ⟨m, v, d, e, r⟩ := g; simp only at hg; subst hg; exact nlSkip m d e r L R hL hR)
    l w (fun i h hi => by show (l[i]).v = true; rw [hl.v i h]; simp [hi]) (L ++ [1] ++ [cv f]) (mt C)
    (by simp [hL]) (by simp)
  rw [List.take_of_length_le (by simp [hl.1])] at h2
  refine h1.trans (h2.trans ?_)
  have h4 := nzF f (L ++ [1]) (gs l ++ mt C) (by simp [hL]) (by simp)
  refine LTM.Reach.trans ?_ (by simpa using h4)
  cases C with
  | nil =>
    have := nlFullB L (cv f :: gs l) hL (by simp)
    simpa using this
  | cons x C =>
    have := nlFullM L (cv f :: gs l) (cv x.1 :: (gs x.2 ++ mt C)) hL (by simp) (by simp)
    simpa using this

/-- A full row `i ≥ 1` zeroed: the carry into the row above. -/
theorem nlRowFull (w ε ρ : Nat) (hw : 1 ≤ w) (hε : 1 ≤ ε) (f f2 : Bool) (l l2 : List Gp)
    (hl : RowP w w ε ρ l) (T N : List Nat) (A : List Row) (C : List Row) (hT : W23 T) (hN : W23 N) :
    LL.Reach (NLc T N (A ++ [(f2, l2)]) (f, l) C) (NLc T N A (f2, l2) ((f, l.map zv) :: C)) := by
  unfold NLc
  have h1 := nlFull w ε ρ f l hl (T ++ 1 :: (N ++ mt (A ++ [(f2, l2)]))) C (by simp [hT.w.w0, hN.w.w0])
  refine (by simpa using h1 : LL.Reach _ _).trans ?_
  obtain ⟨g, lt, rfl⟩ : ∃ g lt, l = g :: lt := by
    cases l with
    | nil => have := hl.1; simp at this; omega
    | cons g lt => exact ⟨g, lt, rfl⟩
  have he : g.e = true := by have := hl.e 0 (by simp); simp at this; simp [this]; omega
  obtain ⟨m, v, d, e, r⟩ := g
  simp only at he; subst he
  have h2 := nz0 m v d r (T ++ 1 :: (N ++ mt (A ++ [(f2, l2)])) ++ [1, cv f]) (gs lt ++ mt C)
    (by simp [hT.w.w0, hN.w.w0]) (by simp)
  have h3 := gpass QGraceful.«NZm» (fun _ => True) zv (fun g _ L R hL hR => by
      obtain ⟨m, v, d, e, r⟩ := g; exact nzG m v d e r L R hL hR) lt (fun _ _ => trivial)
    (T ++ 1 :: (N ++ mt (A ++ [(f2, l2)])) ++ [1, cv f] ++ [cv m, 2, cv d, 3, cv r]) (mt C)
    (by simp [hT.w.w0, hN.w.w0]) (by simp)
  have h4 : LL.Reach (hdR QGraceful.«NZm» (T ++ 1 :: (N ++ mt A) ++ 1 :: ((cv f2 :: gs l2) ++
      1 :: (cv f :: gs ((⟨m, v, d, true, r⟩ :: lt).map zv)))) (mt C))
      (hdR QGraceful.«NLf» (T ++ 1 :: (N ++ mt A) ++ [1]) ((cv f2 :: gs l2) ++ 1 ::
        (cv f :: gs ((⟨m, v, d, true, r⟩ :: lt).map zv) ++ mt C))) := by
    cases C with
    | nil =>
      have := nzEndB (T ++ 1 :: (N ++ mt A)) (cv f2 :: gs l2) (cv f :: gs ((⟨m, v, d, true, r⟩ :: lt).map zv))
        (by simp [hT.w.w0, hN.w.w0]) (by simp) (by simp)
      simpa using this
    | cons x C =>
      have := nzEndM (T ++ 1 :: (N ++ mt A)) (cv f2 :: gs l2) (cv f :: gs ((⟨m, v, d, true, r⟩ :: lt).map zv))
        (cv x.1 :: (gs x.2 ++ mt C)) (by simp [hT.w.w0, hN.w.w0]) (by simp) (by simp) (by simp)
      simpa using this
  simp only [mt_append, mt_cons, mt_nil, List.map_cons, gs_cons, gs_append, ge, zv, cv_t, cv_f, List.append_assoc,
    List.cons_append, List.nil_append, List.append_nil] at h2 h3 h4 ⊢
  exact h2.trans (h3.trans h4)

/-- Row 0 full: no labeling is left, the halt. -/
theorem nlRowHalt (w ρ : Nat) (hw : 1 ≤ w) (f : Bool) (l : List Gp) (hl : RowP w w 0 ρ l)
    (T N : List Nat) (C : List Row) (hT : W23 T) (hN : W23 N) :
    ∃ L R, LL.Reach (NLc T N [] (f, l) C) (hdR QGraceful.«NZ0e» L (2 :: R)) := by
  unfold NLc
  have h1 := nlFull w 0 ρ f l hl (T ++ 1 :: (N ++ mt [])) C (by simp [hT.w.w0, hN.w.w0])
  obtain ⟨g, lt, rfl⟩ : ∃ g lt, l = g :: lt := by
    cases l with
    | nil => have := hl.1; simp at this; omega
    | cons g lt => exact ⟨g, lt, rfl⟩
  have he : g.e = false := by have := hl.e 0 (by simp); simpa using this
  obtain ⟨m, v, d, e, r⟩ := g
  simp only at he; subst he
  have h2 := nzHalt m v d (T ++ 1 :: (N ++ mt []) ++ [1, cv f]) (cv r :: (gs lt ++ mt C))
    (by simp [hT.w.w0, hN.w.w0]) (by simp)
  simp only [mt_nil, gs_cons, ge, cv_f, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil] at h1 h2 ⊢
  exact ⟨_, _, h1.trans h2⟩


/-- `f` with digit `j` one more and the digits after it reset to `lo`. -/
def bump (lo f : Fn) (j : Nat) : Fn := fun k => if k < j then f k else if k = j then f k + 1 else lo k

/-- The odometer's next value, from the digits `0, …, j` (digit `k` runs up to `hi k`); `none` past
the last. -/
def osucc (hi lo f : Fn) : Nat → Option Fn
  | 0 => if f 0 < hi 0 then some (bump lo f 0) else none
  | j + 1 => if f (j + 1) < hi (j + 1) then some (bump lo f (j + 1)) else osucc hi lo f j

/-- The rows hold the labels `Vf` and parent offsets `ρf` (row `j` has `e = j`). -/
def Rep (w : Nat) (Vf ρf : Fn) (rows : List Row) : Prop :=
  rows.length = w + 1 ∧ ∀ j (h : j < rows.length), RowP w (Vf j) j (ρf j) rows[j].2

theorem getElem_mid {α : Type} (A C : List α) (x y : α) (k : Nat) (h1 : k < (A ++ x :: C).length)
    (h2 : k < (A ++ y :: C).length) (hk : k ≠ A.length) : (A ++ x :: C)[k] = (A ++ y :: C)[k] := by
  simp only [List.getElem_append, List.getElem_cons]
  split
  · rfl
  · rw [dif_neg (by omega), dif_neg (by omega)]

theorem getElem_at {α : Type} (A C : List α) (x : α) (h : A.length < (A ++ x :: C).length) :
    (A ++ x :: C)[A.length] = x := by
  simp [List.getElem_append]

/-- Row `j = |A|` replaced. -/
theorem Rep_mid (w : Nat) (Vf Vf' ρf : Fn) (A C : List Row) (x y : Row) (h : Rep w Vf ρf (A ++ x :: C))
    (hy : RowP w (Vf' A.length) A.length (ρf A.length) y.2) (he : ∀ k, k ≠ A.length → Vf k = Vf' k) :
    Rep w Vf' ρf (A ++ y :: C) := by
  refine ⟨by simpa using h.1, fun k hk => ?_⟩
  by_cases hkA : k = A.length
  · subst hkA; rw [getElem_at]; exact hy
  · rw [← getElem_mid A C x y k (by simpa using hk) hk hkA, ← he k hkA]
    exact h.2 k (by simpa using hk)

theorem Rep_row (w : Nat) (Vf ρf : Fn) (A C : List Row) (x : Row) (h : Rep w Vf ρf (A ++ x :: C)) :
    RowP w (Vf A.length) A.length (ρf A.length) x.2 := by
  have := h.2 A.length (by simp)
  rwa [getElem_at] at this

theorem nlRowAt (w j : Nat) (Vf ρf : Fn) (A : List Row) (f : Bool) (l : List Gp) (C : List Row)
    (hA : A.length = j) (hR : Rep w (fun k => if k ≤ j then Vf k else 0) ρf (A ++ (f, l) :: C)) :
    RowP w (Vf j) j (ρf j) l := by
  have := Rep_row w _ ρf A C (f, l) hR
  simpa [hA] using this

theorem nlIncAt (w j : Nat) (N : List Nat) (hN : W23 N) (Vf ρf : Fn) (T : List Nat) (A : List Row) (f : Bool)
    (l : List Gp) (C : List Row) (hT : W23 T) (hA : A.length = j)
    (hR : Rep w (fun k => if k ≤ j then Vf k else 0) ρf (A ++ (f, l) :: C)) (hlt : Vf j < w) :
    ∃ rows, Rep w (bump (fun _ => 0) Vf j) ρf rows ∧
      LL.Reach (NLc T N A (f, l) C) (hdR QGraceful.«CAn» [1] (N ++ mt rows)) := by
  obtain ⟨l', hl', hr⟩ := nlRowInc w (Vf j) j (ρf j) f l (nlRowAt w j Vf ρf A f l C hA hR) hlt T
    (N ++ mt A ++ [1]) (mt C) hT (by simp [hN.w]) (by simp)
  refine ⟨A ++ (f, l') :: C, Rep_mid w _ _ ρf A C (f, l) (f, l') hR (by simpa [hA, bump] using hl') ?_, ?_⟩
  · intro k hk; rw [hA] at hk; simp only [bump]
    by_cases h1 : k < j
    · simp [h1, show k ≤ j by omega]
    · simp [h1, hk, show ¬ k ≤ j by omega]
  · unfold NLc
    simpa using hr

/-- The next labeling, carried from row `j` up (the rows below `j` full, already zeroed). -/
theorem nlRun (w : Nat) (hw : 1 ≤ w) (N : List Nat) (hN : W23 N) (Vf ρf : Fn) (hVf : ∀ k, k ≤ w → Vf k ≤ w) :
    ∀ j, j ≤ w → ∀ T A f l C, W23 T → A.length = j →
      Rep w (fun k => if k ≤ j then Vf k else 0) ρf (A ++ (f, l) :: C) → (∀ k, j < k → k ≤ w → Vf k = w) →
      (∀ g, osucc (fun _ => w) (fun _ => 0) Vf j = some g →
        ∃ rows, Rep w g ρf rows ∧ LL.Reach (NLc T N A (f, l) C) (hdR QGraceful.«CAn» [1] (N ++ mt rows))) ∧
      (osucc (fun _ => w) (fun _ => 0) Vf j = none →
        ∃ L R, LL.Reach (NLc T N A (f, l) C) (hdR QGraceful.«NZ0e» L (2 :: R))) := by
  intro j
  induction j with
  | zero =>
    intro _ T A f l C hT hA hR hfull
    by_cases hlt : Vf 0 < w
    · refine ⟨fun g hg => ?_, fun hg => ?_⟩
      · simp only [osucc, if_pos hlt, Option.some.injEq] at hg; subst hg
        exact nlIncAt w 0 N hN Vf ρf T A f l C hT hA hR hlt
      · simp [osucc, hlt] at hg
    · refine ⟨fun g hg => ?_, fun _ => ?_⟩
      · simp [osucc, hlt] at hg
      · obtain rfl : A = [] := List.eq_nil_of_length_eq_zero hA
        have hl := nlRowAt w 0 Vf ρf [] f l C rfl hR
        rw [show Vf 0 = w by have := hVf 0 (by omega); omega] at hl
        exact nlRowHalt w (ρf 0) hw f l hl T N C hT hN
  | succ j ih =>
    intro hj T A f l C hT hA hR hfull
    by_cases hlt : Vf (j + 1) < w
    · refine ⟨fun g hg => ?_, fun hg => ?_⟩
      · simp only [osucc, if_pos hlt, Option.some.injEq] at hg; subst hg
        exact nlIncAt w (j + 1) N hN Vf ρf T A f l C hT hA hR hlt
      · simp [osucc, hlt] at hg
    · have hV : Vf (j + 1) = w := by have := hVf (j + 1) hj; omega
      have hl := nlRowAt w (j + 1) Vf ρf A f l C hA hR
      rw [hV] at hl
      have hne : A ≠ [] := by intro h; subst h; simp at hA
      obtain ⟨A', x, rfl⟩ : ∃ A' x, A = A' ++ [x] :=
        ⟨A.dropLast, A.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
      obtain ⟨f2, l2⟩ := x
      have hA' : A'.length = j := by simp at hA; omega
      have h1 := nlRowFull w (j + 1) (ρf (j + 1)) hw (by omega) f f2 l l2 hl T N A' C hT hN
      have hR' : Rep w (fun k => if k ≤ j then Vf k else 0) ρf (A' ++ (f2, l2) :: (f, l.map zv) :: C) := by
        have := Rep_mid w _ (fun k => if k ≤ j then Vf k else 0) ρf (A' ++ [(f2, l2)]) C (f, l) (f, l.map zv) hR
          (by simpa [hA', show ¬ j + 1 ≤ j by omega] using hl.zv) (fun k hk => by
            simp only [List.length_append, List.length_singleton, hA'] at hk
            by_cases h1 : k ≤ j
            · simp [h1, show k ≤ j + 1 by omega]
            · simp [h1, show ¬ k ≤ j + 1 by omega])
        simpa using this
      have hos : osucc (fun _ => w) (fun _ => 0) Vf (j + 1) = osucc (fun _ => w) (fun _ => 0) Vf j := by
        simp [osucc, hlt]
      obtain ⟨ih1, ih2⟩ := ih (by omega) T A' f2 l2 ((f, l.map zv) :: C) hT hA' hR' (fun k hk1 hk2 => by
        rcases Nat.eq_or_lt_of_le hk1 with rfl | h
        · exact hV
        · exact hfull k h hk2)
      rw [hos]
      refine ⟨fun g hg => ?_, fun hg => ?_⟩
      · obtain ⟨rows, hr, h2⟩ := ih1 g hg
        exact ⟨rows, hr, h1.trans h2⟩
      · obtain ⟨L, R, h2⟩ := ih2 hg
        exact ⟨L, R, h1.trans h2⟩

/-! ## A candidate: flags, marks and the tally cleared, `d := v` -/


/-- A group after `CA`. -/
def caG' (g : Gp) : Gp := ⟨false, g.v, g.v, g.e, g.r⟩

/-- A row after `CA`. -/
def caR (x : Row) : Row := (false, x.2.map caG')

theorem caPhase (x : Bool) (w : Nat) (A : List Row) (f : Bool) (l : List Gp) :
    LL.Reach (hdR QGraceful.«CAn» [1] (cv x :: (List.replicate w 3 ++ mt (A ++ [(f, l)]))))
      (hdR QGraceful.«SWn» [1] (2 :: (List.replicate w 3 ++ mt ((A ++ [(f, l)]).map caR)))) := by
  have hg : ∀ g, True → ∀ L R, W0123 L → W0123 R → LL.Reach (hdR QGraceful.«CAm» L (ge g ++ R))
      (hdR QGraceful.«CAm» (L ++ ge (caG' g)) R) := by
    intro g _ L R hL hR
    obtain ⟨m, v, d, e, r⟩ := g
    exact caG m v d e r L R hL hR
  have h1 := caN x (rl A ++ cv f :: gs l) w (by simp [cv_lt])
  have h2 := rpass QGraceful.«CAf» QGraceful.«CAm» (fun _ => True) caG' (fun _ => false)
    (fun f L R hL hR => caF f L R hL hR) hg (fun L R hL hR => caM L R hL hR) A (fun _ _ _ _ => trivial)
    (1 :: (2 :: List.replicate w 3 ++ [1])) (cv f :: gs l) (by simp) (by simp [cv_lt])
  have h3 := caF f (1 :: (2 :: List.replicate w 3 ++ [1]) ++ rl (A.map fun x => (false, x.2.map caG')))
    (gs l) (by simp) (by simp)
  have h4 := gpass QGraceful.«CAm» (fun _ => True) caG' hg l (fun _ _ => trivial)
    (1 :: (2 :: List.replicate w 3 ++ [1]) ++ rl (A.map fun x => (false, x.2.map caG')) ++ [2]) []
    (by simp) (by simp)
  have h5 := caEnd ((2 :: List.replicate w 3 ++ [1]) ++ rl (A.map fun x => (false, x.2.map caG')) ++ [2] ++
    gs (l.map caG')) (by simp)
  simp only [List.map_append, List.map_cons, List.map_nil, mt_snoc, caR]
  simp only [List.append_assoc, List.cons_append, List.nil_append, List.append_nil, cv_f] at *
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-! ## The next tree -/

/-- At row `x`'s flag for the next tree; no tally. -/
def TIc (N : List Nat) (A : List Row) (x : Row) (C : List Row) : ZC :=
  hdR QGraceful.«TIf» (1 :: (N ++ mt A ++ [1])) (cv x.1 :: (gs x.2 ++ mt C))

/-- A group with `r := 0`. -/
def rz (g : Gp) : Gp := ⟨g.m, g.v, g.d, g.e, false⟩

/-- Passing the first `ρ` groups (`e = r = 1`). -/
theorem tiPass (w V ε ρ : Nat) (l : List Gp) (hl : RowP w V ε ρ l) (hρ : ρ ≤ ε) (L R : List Nat)
    (hL : W0123 L) (hR : W0123 R) :
    LL.Reach (hdR QGraceful.«TIm» L (gs (l.take ρ) ++ R)) (hdR QGraceful.«TIm» (L ++ gs (l.take ρ)) R) :=
  takePass QGraceful.«TIm» (fun g => g.e = true ∧ g.r = true) (fun g hg L R hL hR => by
      obtain ⟨m, v, d, e, r⟩ := g; obtain ⟨he, hr⟩ := hg; simp only at he hr; subst he; subst hr
      exact tiSkip m v d L R hL hR)
    l ρ (fun i h hi => by
      show (l[i]).e = true ∧ (l[i]).r = true
      rw [hl.e i h, hl.r i h]; simp; omega) L R hL hR

/-- `r` one more (`r < e`): the next candidate. -/
theorem tiRowInc (w V ε ρ : Nat) (f : Bool) (l : List Gp) (hl : RowP w V ε ρ l) (hρ : ρ < ε) (hεw : ε ≤ w)
    (Y R : List Nat) (hY : W123 Y) (hR : W0123 R) :
    ∃ l', RowP w V ε (ρ + 1) l' ∧
      LL.Reach (hdR QGraceful.«TIf» (1 :: Y) (cv f :: (gs l ++ R)))
        (hdR QGraceful.«CAn» [1] (Y ++ cv f :: (gs l' ++ R))) := by
  have hρl : ρ < l.length := by rw [hl.1]; omega
  obtain ⟨g, hg⟩ : ∃ g, g = l[ρ] := ⟨_, rfl⟩
  have he : g.e = true := by rw [hg, hl.e ρ hρl]; simp [hρ]
  have hr : g.r = false := by rw [hg, hl.r ρ hρl]; simp
  refine ⟨l.set ρ ⟨g.m, g.v, g.d, g.e, true⟩, ⟨by simp [hl.1], fun i hi => ?_⟩, ?_⟩
  · rw [List.getElem_set]
    by_cases hiρ : ρ = i
    · subst hiρ
      rw [if_pos rfl]
      simp only [pj, hg, hl.v ρ hρl, hl.e ρ hρl, Nat.lt_add_one, decide_true]
    · rw [if_neg hiρ, hl.2 i (by simpa using hi)]
      simp only [Prod.mk.injEq, true_and]
      by_cases h : i < ρ
      · simp [h, show i < ρ + 1 by omega]
      · simp [h, show ¬ i < ρ + 1 by omega]
  · rw [List.set_eq_take_append_cons_drop, if_pos hρl]
    obtain ⟨P, hP⟩ : ∃ P, P = l.take ρ := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = l.drop (ρ + 1) := ⟨_, rfl⟩
    have hsp : l = P ++ g :: Q := by rw [hP, hQ, hg]; exact split_at l ρ hρl
    have h2 := tiPass w V ε ρ l hl (by omega) (1 :: Y ++ [cv f]) (ge g ++ gs Q ++ R) (by simp [hY.w0]) (by simp [hR])
    rw [← hP] at h2
    rw [← hP, ← hQ, hsp]
    have h1 := tiF f (1 :: Y) (gs (P ++ g :: Q) ++ R) (by simp [hY.w0]) (by simp [hR])
    have h3 := tiInc g.m g.v g.d [] (Y ++ cv f :: gs P) (gs Q ++ R) (by simp) (by simp [hY]) (by simp [hR])
    obtain ⟨m, v, d, e, r⟩ := g
    simp only at he hr; subst he; subst hr
    simp only [ge, gs_append, gs_cons, cv_t, cv_f, List.append_assoc, List.cons_append, List.nil_append,
      List.length_nil, List.replicate_zero] at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

/-- `r = e`: to the reset of the row. -/
theorem tiToTR (w V ε : Nat) (f : Bool) (l : List Gp) (hl : RowP w V ε ε l) (hεw : ε ≤ w) (L : List Nat)
    (C : List Row) (hL : W0123 L) :
    LL.Reach (hdR QGraceful.«TIf» (L ++ [1]) (cv f :: (gs l ++ mt C)))
      (hdR QGraceful.«TRf» (L ++ [1]) (cv f :: (gs l ++ mt C))) := by
  have h1 := tiF f (L ++ [1]) (gs l ++ mt C) (by simp [hL]) (by simp)
  refine h1.trans ?_
  rcases Nat.lt_or_ge ε w with hlt | hge
  · have hεl : ε < l.length := by rw [hl.1]; exact hlt
    obtain ⟨P, hP⟩ : ∃ P, P = l.take ε := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = l.drop (ε + 1) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, g = l[ε] := ⟨_, rfl⟩
    have he : g.e = false := by rw [hg, hl.e ε hεl]; simp
    have hr : g.r = false := by rw [hg, hl.r ε hεl]; simp
    have hsp : l = P ++ g :: Q := by rw [hP, hQ, hg]; exact split_at l ε hεl
    have h2 := tiPass w V ε ε l hl (Nat.le_refl _) (L ++ [1] ++ [cv f]) (ge g ++ gs Q ++ mt C) (by simp [hL])
      (by simp)
    rw [← hP] at h2
    rw [hsp]
    have h3 := tiOv g.m g.v g.d L (cv f :: gs P) (gs Q ++ mt C) hL (by simp) (by simp)
    obtain ⟨m, v, d, e, r⟩ := g
    simp only at he hr; subst he; subst hr
    simp only [ge, gs_append, gs_cons, cv_f, List.append_assoc, List.cons_append, List.nil_append] at h2 h3 ⊢
    exact h2.trans h3
  · obtain rfl : ε = w := by omega
    have h2 := tiPass ε V ε ε l hl (Nat.le_refl _) (L ++ [1] ++ [cv f]) (mt C) (by simp [hL]) (by simp)
    rw [List.take_of_length_le (by simp [hl.1])] at h2
    refine h2.trans ?_
    cases C with
    | nil =>
      have := tiFullB L (cv f :: gs l) hL (by simp)
      simpa using this
    | cons x C =>
      have := tiFullM L (cv f :: gs l) (cv x.1 :: (gs x.2 ++ mt C)) hL (by simp) (by simp)
      simpa using this

/-- A row `i ≥ 1` reset to `r = 1`: the carry into the row above. -/
theorem trRow (w V ε : Nat) (hw : 1 ≤ w) (hε : 1 ≤ ε) (f f2 : Bool) (l l2 : List Gp) (hl : RowP w V ε ε l)
    (N : List Nat) (A C : List Row) (hN : W23 N) (hεw : ε ≤ w) :
    ∃ l', RowP w V ε 1 l' ∧ LL.Reach (TIc N (A ++ [(f2, l2)]) (f, l) C) (TIc N A (f2, l2) ((f, l') :: C)) := by
  obtain ⟨g, lt, rfl⟩ : ∃ g lt, l = g :: lt := by
    cases l with
    | nil => have := hl.1; simp at this; omega
    | cons g lt => exact ⟨g, lt, rfl⟩
  have he : g.e = true := by have := hl.e 0 (by simp); simp at this; simp [this]; omega
  refine ⟨⟨g.m, g.v, g.d, g.e, true⟩ :: lt.map rz, ⟨by simpa using hl.1, fun i hi => ?_⟩, ?_⟩
  · cases i with
    | zero => simp only [List.getElem_cons_zero, pj, Nat.zero_lt_one, decide_true]
              have := hl.2 0 (by simp); simp only [List.getElem_cons_zero, pj, Prod.mk.injEq] at this
              simp [this.1, this.2.1]
    | succ i =>
      have := hl.2 (i + 1) (by simpa using hi)
      simp only [List.getElem_cons_succ, List.getElem_map, pj, rz, Prod.mk.injEq] at this ⊢
      simp [this.1, this.2.1]
  · unfold TIc
    have h1 := tiToTR w V ε f (g :: lt) hl hεw (1 :: (N ++ mt (A ++ [(f2, l2)]))) C (by simp [hN.w.w0])
    have h2 := trF f (1 :: (N ++ mt (A ++ [(f2, l2)])) ++ [1]) (gs (g :: lt) ++ mt C) (by simp [hN.w.w0]) (by simp)
    obtain ⟨m, v, d, e, r⟩ := g
    simp only at he; subst he
    have h3 := tr0 m v d r (1 :: (N ++ mt (A ++ [(f2, l2)])) ++ [1] ++ [cv f]) (gs lt ++ mt C)
      (by simp [hN.w.w0]) (by simp)
    have h4 := gpass QGraceful.«TRm» (fun _ => True) rz (fun g _ L R hL hR => by
        obtain ⟨m, v, d, e, r⟩ := g; exact trG m v d e r L R hL hR) lt (fun _ _ => trivial)
      (1 :: (N ++ mt (A ++ [(f2, l2)])) ++ [1] ++ [cv f] ++ [cv m, cv v, cv d, 3, 3]) (mt C)
      (by simp [hN.w.w0]) (by simp)
    have h5 : LL.Reach (hdR QGraceful.«TRm» (1 :: (N ++ mt A) ++ 1 :: ((cv f2 :: gs l2) ++
        1 :: (cv f :: gs (⟨m, v, d, true, true⟩ :: lt.map rz)))) (mt C))
        (hdR QGraceful.«TIf» (1 :: (N ++ mt A) ++ [1]) ((cv f2 :: gs l2) ++ 1 ::
          (cv f :: gs (⟨m, v, d, true, true⟩ :: lt.map rz) ++ mt C))) := by
      cases C with
      | nil =>
        have := trEndB (1 :: (N ++ mt A)) (cv f2 :: gs l2) (cv f :: gs (⟨m, v, d, true, true⟩ :: lt.map rz))
          (by simp [hN.w.w0]) (by simp) (by simp)
        simpa using this
      | cons x C =>
        have := trEndM (1 :: (N ++ mt A)) (cv f2 :: gs l2) (cv f :: gs (⟨m, v, d, true, true⟩ :: lt.map rz))
          (cv x.1 :: (gs x.2 ++ mt C)) (by simp [hN.w.w0]) (by simp) (by simp) (by simp)
        simpa using this
    simp only [mt_append, mt_cons, mt_nil, gs_cons, ge, cv_t, List.append_assoc,
      List.cons_append, List.nil_append, List.append_nil] at h1 h2 h3 h4 h5 ⊢
    exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- Row 0 reached: every tree done, `n + 1`. -/
theorem trSUrow (w V : Nat) (hw : 1 ≤ w) (f : Bool) (l : List Gp) (hl : RowP w V 0 0 l) (C : List Row) :
    LL.Reach (TIc (List.replicate (w + 1) 3) [] (f, l) C)
      (hdR QGraceful.«BA» (1 :: List.replicate (w + 1) 3 ++ [3]) []) := by
  unfold TIc
  have h1 := tiToTR w V 0 f l hl (by omega) (1 :: (List.replicate (w + 1) 3 ++ mt [])) C (by simp)
  have h2 := trF f (1 :: (List.replicate (w + 1) 3 ++ mt []) ++ [1]) (gs l ++ mt C) (by simp) (by simp)
  obtain ⟨g, lt, rfl⟩ : ∃ g lt, l = g :: lt := by
    cases l with
    | nil => have := hl.1; simp at this; omega
    | cons g lt => exact ⟨g, lt, rfl⟩
  have he : g.e = false := by have := hl.e 0 (by simp); simpa using this
  obtain ⟨m, v, d, e, r⟩ := g
  simp only at he; subst he
  have h3 := trSU f m v d (cv r :: (gs lt ++ mt C)) (w + 1) (by simp)
  simp only [mt_nil, gs_cons, ge, cv_f, List.append_assoc, List.cons_append, List.nil_append,
    List.append_nil] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

theorem tiRowAt (w j : Nat) (ρf : Fn) (A : List Row) (f : Bool) (l : List Gp) (C : List Row)
    (hA : A.length = j) (hR : Rep w (fun _ => 0) (fun k => if k ≤ j then ρf k else 1) (A ++ (f, l) :: C)) :
    RowP w 0 j (ρf j) l := by
  have := Rep_row w _ _ A C (f, l) hR
  simpa [hA] using this

/-- The next tree, carried from row `j` up (the rows below `j` reset to `r = 1`). -/
theorem tiRun (w : Nat) (hw : 1 ≤ w) (ρf : Fn) (hρ : ∀ k, k ≤ w → ρf k ≤ k) :
    ∀ j, j ≤ w → ∀ A f l C, A.length = j →
      Rep w (fun _ => 0) (fun k => if k ≤ j then ρf k else 1) (A ++ (f, l) :: C) →
      (∀ k, j < k → k ≤ w → ρf k = k) →
      (∀ g, osucc (fun k => k) (fun _ => 1) ρf j = some g →
        ∃ rows, Rep w (fun _ => 0) g rows ∧
          LL.Reach (TIc (List.replicate (w + 1) 3) A (f, l) C)
            (hdR QGraceful.«CAn» [1] (List.replicate (w + 1) 3 ++ mt rows))) ∧
      (osucc (fun k => k) (fun _ => 1) ρf j = none →
        LL.Reach (TIc (List.replicate (w + 1) 3) A (f, l) C)
          (hdR QGraceful.«BA» (1 :: List.replicate (w + 1) 3 ++ [3]) [])) := by
  intro j
  induction j with
  | zero =>
    intro _ A f l C hA hR _
    have h0 : ρf 0 = 0 := by have := hρ 0 (by omega); omega
    refine ⟨fun g hg => by simp [osucc, h0] at hg, fun _ => ?_⟩
    obtain rfl : A = [] := List.eq_nil_of_length_eq_zero hA
    have hl := tiRowAt w 0 ρf [] f l C rfl hR
    rw [h0] at hl
    exact trSUrow w 0 hw f l hl C
  | succ j ih =>
    intro hj A f l C hA hR hfull
    have hl := tiRowAt w (j + 1) ρf A f l C hA hR
    by_cases hlt : ρf (j + 1) < j + 1
    · refine ⟨fun g hg => ?_, fun hg => by simp [osucc, hlt] at hg⟩
      simp only [osucc, if_pos hlt, Option.some.injEq] at hg; subst hg
      obtain ⟨l', hl', hr⟩ := tiRowInc w 0 (j + 1) (ρf (j + 1)) f l hl hlt hj
        (List.replicate (w + 1) 3 ++ mt A ++ [1]) (mt C) (by simp) (by simp)
      refine ⟨A ++ (f, l') :: C, ?_, by unfold TIc; simpa using hr⟩
      refine ⟨by simpa using hR.1, fun k hk => ?_⟩
      by_cases hkA : k = A.length
      · subst hkA; rw [getElem_at]; simpa [hA, bump] using hl'
      · rw [← getElem_mid A C (f, l) (f, l') k (by simpa using hk) hk hkA]
        have := hR.2 k (by simpa using hk)
        rw [hA] at hkA
        by_cases h1 : k < j + 1
        · simpa [bump, h1, show k ≤ j + 1 by omega] using this
        · simpa [bump, h1, hkA, show ¬ k ≤ j + 1 by omega] using this
    · have hV : ρf (j + 1) = j + 1 := by have := hρ (j + 1) hj; omega
      rw [hV] at hl
      have hne : A ≠ [] := by intro h; subst h; simp at hA
      obtain ⟨A', x, rfl⟩ : ∃ A' x, A = A' ++ [x] :=
        ⟨A.dropLast, A.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
      obtain ⟨f2, l2⟩ := x
      have hA' : A'.length = j := by simp at hA; omega
      obtain ⟨l', hl', h1⟩ := trRow w 0 (j + 1) hw (by omega) f f2 l l2 hl (List.replicate (w + 1) 3) A' C
        (by simp) hj
      have hR' : Rep w (fun _ => 0) (fun k => if k ≤ j then ρf k else 1) (A' ++ (f2, l2) :: (f, l') :: C) := by
        have : Rep w (fun _ => 0) (fun k => if k ≤ j then ρf k else 1) ((A' ++ [(f2, l2)]) ++ (f, l') :: C) := by
          refine ⟨by simpa using hR.1, fun k hk => ?_⟩
          by_cases hkA : k = (A' ++ [(f2, l2)]).length
          · subst hkA; rw [getElem_at]; simpa [hA', show ¬ j + 1 ≤ j by omega] using hl'
          · rw [← getElem_mid (A' ++ [(f2, l2)]) C (f, l) (f, l') k (by simpa using hk) hk hkA]
            have := hR.2 k (by simpa using hk)
            simp only [List.length_append, List.length_singleton, hA'] at hkA
            by_cases h1 : k ≤ j
            · simpa [h1, show k ≤ j + 1 by omega] using this
            · simpa [h1, show ¬ k ≤ j + 1 by omega] using this
        simpa using this
      have hos : osucc (fun k => k) (fun _ => 1) ρf (j + 1) = osucc (fun k => k) (fun _ => 1) ρf j := by
        simp [osucc, hlt]
      obtain ⟨ih1, ih2⟩ := ih (by omega) A' f2 l2 ((f, l') :: C) hA' hR' (fun k hk1 hk2 => by
        rcases Nat.eq_or_lt_of_le hk1 with rfl | h
        · exact hV
        · exact hfull k h hk2)
      rw [hos]
      exact ⟨fun g hg => by obtain ⟨rows, hr, h2⟩ := ih1 g hg; exact ⟨rows, hr, h1.trans h2⟩,
        fun hg => h1.trans (ih2 hg)⟩

/-- A graceful labeling found: every `v := 0`, to the last row for the next tree. -/
theorem grPhase (w : Nat) (l0 l1 : List Gp) (R : List (List Gp)) :
    ∃ A z, A ++ [z] = ((true, mk w l0) :: (l1 :: R).map fun l => (false, mk w l)).map
        (fun x => (x.1, x.2.map zv)) ∧
      LL.Reach (DNc true w l0 (l1 :: R)) (TIc (List.replicate (w + 1) 3) A z []) := by
  obtain ⟨rows, hrows⟩ : ∃ rows, rows = (true, mk w l0) :: (l1 :: R).map fun l => (false, mk w l) := ⟨_, rfl⟩
  have hne : rows ≠ [] := by rw [hrows]; simp
  obtain ⟨B, z, hBz⟩ : ∃ B z, rows = B ++ [z] := ⟨rows.dropLast, rows.getLast hne,
    (List.dropLast_concat_getLast hne).symm⟩
  refine ⟨B.map fun x => (x.1, x.2.map zv), (z.1, z.2.map zv), by rw [← hrows, hBz]; simp, ?_⟩
  unfold DNc qDN TIc
  simp only [ite_true]
  rw [← hrows, hBz, mt_snoc]
  have h1 := grN [1, 3] (rl B ++ cv z.1 :: gs z.2) w (by simp) (by simp)
  have h2 := rpass QGraceful.«GRf» QGraceful.«GRm» (fun _ => True) zv id
    (fun f L R hL hR => grF f L R hL hR)
    (fun g _ L R hL hR => by obtain ⟨m, v, d, e, r⟩ := g; exact grG m v d e r L R hL hR)
    (fun L R hL hR => grM L R hL hR) B (fun _ _ _ _ => trivial) ([1, 3] ++ (List.replicate w 3 ++ [1]))
    (cv z.1 :: gs z.2) (by simp) (by simp)
  have h3 := grF z.1 ([1, 3] ++ (List.replicate w 3 ++ [1]) ++ rl (B.map fun x => (id x.1, x.2.map zv)))
    (gs z.2) (by simp) (by simp)
  have h4 := gpass QGraceful.«GRm» (fun _ => True) zv
    (fun g _ L R hL hR => by obtain ⟨m, v, d, e, r⟩ := g; exact grG m v d e r L R hL hR) z.2
    (fun _ _ => trivial) ([1, 3] ++ (List.replicate w 3 ++ [1]) ++ rl (B.map fun x => (id x.1, x.2.map zv)) ++
      [cv z.1]) [] (by simp) (by simp)
  have h5 := grEnd (1 :: 3 :: (List.replicate w 3 ++ mt (B.map fun x => (x.1, x.2.map zv))))
    (cv z.1 :: gs (z.2.map zv)) (by simp) (by simp)
  have e := mt_rl (B.map fun x => (x.1, x.2.map zv)) (cv z.1 :: gs (z.2.map zv))
  simp only [id, List.replicate_succ, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
    mt_nil] at h1 h2 h3 h4 h5 e ⊢
  rw [e] at h5
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-! ## Building the rows of a new `n` -/

theorem tg_congr (μ V δ ε ρ μ' V' δ' ε' ρ' k n : Nat)
    (h : ∀ j, k ≤ j → j < k + n → grp μ V δ ε ρ j = grp μ' V' δ' ε' ρ' j) :
    tg μ V δ ε ρ k n = tg μ' V' δ' ε' ρ' k n := seg_congr _ _ n k h

theorem gs_zero : ∀ n k, gs (tg 0 0 0 0 0 k n) = List.replicate (5 * n) 2 := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih =>
    intro k
    unfold tg at ih ⊢
    rw [seg_succ, gs_cons, ih, show 5 * (n + 1) = 5 + 5 * n by omega, rep_add]
    simp [ge, grp]

theorem b1Loop : ∀ b a z, LL.Reach (hdR QGraceful.«B1n» [1] (List.replicate a 2 ++ List.replicate b 3 ++
    1 :: 2 :: List.replicate z 2))
    (hdR QGraceful.«B1n» [1] (List.replicate (a + b) 2 ++ 1 :: 2 :: List.replicate (z + 5 * b) 2)) := by
  intro b
  induction b with
  | zero => intro a z; simpa using LTM.Reach.refl LL _
  | succ b ih =>
    intro a z
    have h1 := b1Step a b z
    have h2 := ih (a + 1) (z + 5)
    rw [show a + 1 + b = a + (b + 1) by omega, show z + 5 + 5 * b = z + 5 * (b + 1) by omega] at h2
    refine LTM.Reach.trans ?_ h2
    rw [List.replicate_succ, rep_add z 5]
    simpa [List.replicate_succ] using h1

/-- An old row (copied from, every group marked) and the last row built, `j`. -/
def bOld (w j : Nat) : Row := (false, tg w 0 0 j (min j 1) 0 w)
def bNew (w j : Nat) : Row := (false, tg 0 0 0 j (min j 1) 0 w)

/-- Rows `0, …, i` built. -/
def RWc (w i : Nat) : ZC :=
  hdR QGraceful.«RWn» [1] (List.replicate (i + 1) 2 ++ List.replicate (w - i) 3 ++
    mt (seg (bOld w) 0 i ++ [bNew w i]))

theorem buildRow0 (w : Nat) (hw : 1 ≤ w) :
    LL.Reach (hdR QGraceful.«BA» (1 :: List.replicate (w + 1) 3) []) (RWc w 0) := by
  obtain ⟨b, rfl⟩ : ∃ b, w = b + 1 := ⟨w - 1, by omega⟩
  have h1 := ba b
  have h2 := b1Loop b 2 5
  have h3 := b1End (b + 1) (5 + 5 * b)
  unfold RWc bNew
  simp only [seg_zero, List.nil_append, mt_cons, mt_nil, cv_f, List.append_nil]
  rw [show min 0 1 = 0 from rfl, gs_zero, show 5 * (b + 1) = 5 + 5 * b by omega]
  rw [show 2 + b = b + 1 + 1 by omega] at h2
  simp only [List.replicate_succ, List.replicate, List.append_assoc, List.cons_append, List.nil_append,
    Nat.sub_zero, Nat.zero_add] at h1 h2 h3 ⊢
  exact h1.trans (h2.trans h3)

/-- Copying the source row's first `c` groups onto the new row (its `e`, the rest `0`). -/
theorem cpLoop (w i ρ : Nat) (L0 : List Nat) (hL0 : W0123 L0) :
    ∀ c, c ≤ w → LL.Reach (hdR QGraceful.«CPf» (L0 ++ [1]) (cv false :: (gs (tg 0 0 0 i ρ 0 w) ++ [1, 2])))
      (hdR QGraceful.«CPf» (L0 ++ [1]) (cv false :: (gs (tg c 0 0 i ρ 0 w) ++ 1 :: 2 :: gs (tg 0 0 0 i 0 0 c)))) := by
  intro c
  induction c with
  | zero => intro _; simpa [tg] using LTM.Reach.refl LL _
  | succ c ih =>
    intro hc
    refine (ih (by omega)).trans ?_
    rw [tg_at c 0 0 i ρ w c (by omega), tg_mark c 0 0 i ρ w c (by omega) rfl]
    obtain ⟨P, hP⟩ : ∃ P, P = tg c 0 0 i ρ 0 c := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, Q = tg c 0 0 i ρ (c + 1) (w - c - 1) := ⟨_, rfl⟩
    have hPm : ∀ g ∈ P, g.m = true := hP ▸ tg_marked c _ _ _ _ c (Nat.le_refl _)
    rw [← hP, ← hQ]
    have hN : tg 0 0 0 i 0 0 (c + 1) = tg 0 0 0 i 0 0 c ++ [grp 0 0 0 i 0 c] := by unfold tg; rw [seg_snoc, Nat.zero_add]
    rw [hN]
    have h1 := cpFlag false (L0 ++ [1]) (gs (P ++ grp c 0 0 i ρ c :: Q) ++ 1 :: 2 :: gs (tg 0 0 0 i 0 0 c))
      (by simp [hL0]) (by simp)
    have h2 := mpass QGraceful.«CPm» cpSkip P hPm (L0 ++ [1] ++ [cv false])
      (ge (grp c 0 0 i ρ c) ++ gs Q ++ 1 :: 2 :: gs (tg 0 0 0 i 0 0 c)) (by simp [hL0]) (by simp)
    have h3 := cpCopy false false (decide (c < i)) (decide (c < ρ)) L0 (cv false :: gs P) (gs Q)
      (2 :: gs (tg 0 0 0 i 0 0 c)) hL0 (by simp) (by simp) (by simp)
    simp only [gs_append, gs_cons, gs_nil, ge, grp, Nat.lt_irrefl, decide_false, Nat.lt_add_one, decide_true,
      Nat.not_lt_zero, cv_f, cv_t, List.append_assoc, List.cons_append, List.nil_append, List.append_nil]
      at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

/-- The new row's `e` one more and `r = 1`. -/
theorem feRow (w i : Nat) (hi : i < w) (Y : List Nat) (hY : W123 Y) :
    LL.Reach (hdR QGraceful.«FE» (1 :: Y) (2 :: gs (tg 0 0 0 i 0 0 w)))
      (hdR QGraceful.«RWn» [1] (Y ++ 2 :: gs (tg 0 0 0 (i + 1) 1 0 w))) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi1
  · rw [tg_at 0 0 0 0 0 w 0 hi, tg_at 0 0 0 1 1 w 0 hi,
      tg_congr 0 0 0 1 1 0 0 0 0 0 1 (w - 0 - 1) (fun j h1 _ => by simp [grp]; omega)]
    have := fe0 Y (gs (tg 0 0 0 0 0 1 (w - 0 - 1))) hY (by simp)
    simpa [tg, grp, ge] using this
  · have e1 : tg 0 0 0 i 0 0 w = grp 0 0 0 i 0 0 :: (tg 0 0 0 i 0 1 (i - 1) ++ grp 0 0 0 i 0 i ::
        tg 0 0 0 i 0 (i + 1) (w - i - 1)) := by
      obtain ⟨m, rfl⟩ : ∃ m, w = 1 + (i - 1) + (m + 1) := ⟨w - i - 1, by omega⟩
      unfold tg
      rw [seg_add, seg_add, seg_succ, seg_succ, seg_zero]
      simp only [Nat.zero_add, List.cons_append, List.nil_append]
      rw [show 1 + (i - 1) = i by omega, show i + (m + 1) - i - 1 = m by omega]
    have e2 : tg 0 0 0 (i + 1) 1 0 w = grp 0 0 0 (i + 1) 1 0 :: (tg 0 0 0 i 0 1 (i - 1) ++
        grp 0 0 0 (i + 1) 1 i :: tg 0 0 0 i 0 (i + 1) (w - i - 1)) := by
      rw [← tg_congr 0 0 0 (i + 1) 1 0 0 0 i 0 1 (i - 1) (fun j h1 h2 => by simp [grp]; omega),
        ← tg_congr 0 0 0 (i + 1) 1 0 0 0 i 0 (i + 1) (w - i - 1) (fun j h1 h2 => by simp [grp]; omega)]
      obtain ⟨m, rfl⟩ : ∃ m, w = 1 + (i - 1) + (m + 1) := ⟨w - i - 1, by omega⟩
      unfold tg
      rw [seg_add, seg_add, seg_succ, seg_succ, seg_zero]
      simp only [Nat.zero_add, List.cons_append, List.nil_append]
      rw [show 1 + (i - 1) = i by omega, show i + (m + 1) - i - 1 = m by omega]
    rw [e1, e2]
    have hmid : ∀ g ∈ tg 0 0 0 i 0 1 (i - 1), g = ⟨false, false, false, true, false⟩ := by
      intro g hg; obtain ⟨j, h1, h2, rfl⟩ := mem_seg _ _ _ _ hg; simp [grp]; omega
    have h1 := fe1 (1 :: Y) (gs (tg 0 0 0 i 0 1 (i - 1) ++ grp 0 0 0 i 0 i :: tg 0 0 0 i 0 (i + 1) (w - i - 1)))
      (by simp [hY.w0]) (by simp)
    have h2 := gpass QGraceful.«FEm» (fun g => g = ⟨false, false, false, true, false⟩) id (fun g hg L R hL hR => by
        subst hg; exact feSkip L R hL hR) _ hmid (1 :: Y ++ [2, 2, 2, 2, 3, 3])
      (gs (grp 0 0 0 i 0 i :: tg 0 0 0 i 0 (i + 1) (w - i - 1))) (by simp [hY.w0]) (by simp)
    have h3 := feEnd (Y ++ [2, 2, 2, 2, 3, 3] ++ gs (tg 0 0 0 i 0 1 (i - 1)))
      (2 :: gs (tg 0 0 0 i 0 (i + 1) (w - i - 1))) (by simp [hY]) (by simp)
    simp only [List.map_id, gs_append, gs_cons, ge, grp, Nat.lt_irrefl, decide_false, Nat.lt_add_one, decide_true,
      cv_f, cv_t, List.append_assoc, List.cons_append, List.nil_append, List.append_nil,
      show (0 < i) = True from propext ⟨fun _ => trivial, fun _ => hi1⟩, decide_true,
      Nat.not_lt_zero, Nat.zero_lt_one, show ¬ i < 1 by omega] at h1 h2 h3 ⊢
    exact h1.trans (h2.trans h3)

theorem rwStep (w i : Nat) (hi : i < w) : LL.Reach (RWc w i) (RWc w (i + 1)) := by
  unfold RWc
  obtain ⟨A, hA⟩ : ∃ A, A = seg (bOld w) 0 i := ⟨_, rfl⟩
  have hsA : seg (bOld w) 0 (i + 1) = A ++ [bOld w i] := by rw [hA, seg_snoc, Nat.zero_add]
  rw [← hA, hsA, show w - i = (w - i - 1) + 1 by omega, List.replicate_succ, rep_add (i + 1) 1]
  unfold bNew bOld
  rw [show min (i + 1) 1 = 1 by omega, show w - (i + 1) = w - i - 1 by omega]
  obtain ⟨L0, hL0⟩ : ∃ L0, L0 = 1 :: (List.replicate (i + 1) 2 ++ 2 :: (List.replicate (w - i - 1) 3 ++ mt A)) :=
    ⟨_, rfl⟩
  have hw0 : W0123 L0 := by rw [hL0]; simp
  have h1 := rwStart (mt A) (cv false :: gs (tg 0 0 0 i (min i 1) 0 w)) (i + 1) (w - i - 1) (by simp) (by simp)
  have h2 := cpLoop w i (min i 1) L0 hw0 w (Nat.le_refl _)
  have h3 := cpFlag false (L0 ++ [1]) (gs (tg w 0 0 i (min i 1) 0 w) ++ 1 :: 2 :: gs (tg 0 0 0 i 0 0 w))
    (by simp [hw0]) (by simp)
  have h4 := mpass QGraceful.«CPm» cpSkip (tg w 0 0 i (min i 1) 0 w) (tg_marked w _ _ _ _ w (Nat.le_refl _))
    (L0 ++ [1] ++ [cv false]) (1 :: 2 :: gs (tg 0 0 0 i 0 0 w)) (by simp [hw0]) (by simp)
  have h5 := cpDone (L0 ++ [1] ++ [cv false] ++ gs (tg w 0 0 i (min i 1) 0 w)) (2 :: gs (tg 0 0 0 i 0 0 w))
    (by simp [hw0]) (by simp)
  have h6 := feRow w i hi ((List.replicate (i + 1) 2 ++ 2 :: (List.replicate (w - i - 1) 3 ++ mt A)) ++
    [1, cv false] ++ gs (tg w 0 0 i (min i 1) 0 w) ++ [1]) (by simp)
  rw [hL0] at h2 h3 h4 h5
  simp only [mt_append, mt_cons, mt_nil, cv_f, List.replicate, List.append_assoc, List.cons_append,
    List.nil_append, List.append_nil] at h1 h2 h3 h4 h5 h6 ⊢
  exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

theorem getElem_seg {α : Type} (F : Nat → α) : ∀ n k i (h : i < (seg F k n).length), (seg F k n)[i] = F (k + i) := by
  intro n
  induction n with
  | zero => intro k i h; simp at h
  | succ n ih =>
    intro k i h
    cases i with
    | zero => rfl
    | succ i =>
      simp only [seg_succ, List.getElem_cons_succ]
      rw [ih (k + 1) i (by simpa using h)]
      congr 1; omega

theorem RowP_tg (μ V δ ε ρ w : Nat) : RowP w V ε ρ (tg μ V δ ε ρ 0 w) := by
  refine ⟨by simp [tg], fun i hi => ?_⟩
  unfold tg at hi ⊢
  rw [getElem_seg]
  simp [pj, grp]

/-- Every row built: the first candidate (labels `0`, the path `r = 1`). -/
theorem build (w : Nat) (hw : 1 ≤ w) :
    ∃ rows, Rep w (fun _ => 0) (fun k => min k 1) rows ∧
      LL.Reach (hdR QGraceful.«BA» (1 :: List.replicate (w + 1) 3) [])
        (hdR QGraceful.«CAn» [1] (List.replicate (w + 1) 3 ++ mt rows)) := by
  have hloop : ∀ i, i ≤ w → LL.Reach (RWc w 0) (RWc w i) := by
    intro i
    induction i with
    | zero => intro _; exact LTM.Reach.refl LL _
    | succ i ih => intro hi; exact (ih (by omega)).trans (rwStep w i (by omega))
  refine ⟨seg (bOld w) 0 w ++ [bNew w w], ⟨by simp, fun j hj => ?_⟩,
    (buildRow0 w hw).trans ((hloop w (Nat.le_refl _)).trans ?_)⟩
  · by_cases hjw : j < w
    · rw [List.getElem_append_left (by simpa using hjw)]
      rw [getElem_seg]
      simpa [bOld] using RowP_tg w 0 0 j (min j 1) w
    · obtain rfl : j = w := by simp at hj; omega
      rw [List.getElem_append_right (by simp)]
      simpa [bNew] using RowP_tg 0 0 0 j (min j 1) j
  · unfold RWc
    rw [Nat.sub_self, List.replicate_zero, List.append_nil, mt_snoc]
    exact rwEnd _ (w + 1) (by simp)

/-! ## Column counts, permutations, graceful labelings -/

theorem countP_le_split (a : Nat) (l : List Nat) :
    l.countP (fun x => decide (a ≤ x)) = l.countP (fun x => decide (a < x)) + l.count a := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.countP_cons, List.countP_cons, List.count_cons, ih]
    by_cases h1 : a < x
    · simp [h1, Nat.le_of_lt h1, show x ≠ a by omega]; omega
    · by_cases h2 : x = a
      · subst h2; simp <;> omega
      · simp [h1, h2, show ¬ a ≤ x by omega]

/-- Lists of values `≤ w`, of one length, with the same number of values above each `c < w`, are
permutations of each other. -/
theorem perm_of_countP (w : Nat) (l₁ l₂ : List Nat) (hlen : l₁.length = l₂.length)
    (h₁ : ∀ x ∈ l₁, x ≤ w) (h₂ : ∀ x ∈ l₂, x ≤ w)
    (h : ∀ c, c < w → l₁.countP (fun x => decide (c < x)) = l₂.countP (fun x => decide (c < x))) :
    l₁.Perm l₂ := by
  have hall : ∀ c, l₁.countP (fun x => decide (c < x)) = l₂.countP (fun x => decide (c < x)) := by
    intro c
    by_cases hc : c < w
    · exact h c hc
    · rw [List.countP_eq_zero.2 (fun x hx => by have := h₁ x hx; simp; omega),
        List.countP_eq_zero.2 (fun x hx => by have := h₂ x hx; simp; omega)]
  have hle : ∀ a (l : List Nat), l.countP (fun x => decide (a ≤ x)) =
      if a = 0 then l.length else l.countP (fun x => decide (a - 1 < x)) := by
    intro a l
    split
    · subst a; exact List.countP_eq_length.2 (fun x _ => by simp)
    · exact List.countP_congr (fun x _ => by simp; omega)
  refine List.perm_iff_count.2 fun a => ?_
  have e₁ := countP_le_split a l₁
  have e₂ := countP_le_split a l₂
  rw [hle] at e₁ e₂
  by_cases ha : a = 0
  · rw [if_pos ha] at e₁ e₂; rw [hlen, hall] at e₁; omega
  · rw [if_neg ha] at e₁ e₂; rw [hall, hall] at e₁; omega

theorem countP_perm (l₁ l₂ : List Nat) (h : l₁.Perm l₂) (c : Nat) :
    l₁.countP (fun x => decide (c < x)) = l₂.countP (fun x => decide (c < x)) := h.countP_eq _

theorem dl_decide (P Q : Prop) [Decidable P] [Decidable Q] :
    dl (decide P) (decide Q) = (if P then 1 else 0) - (if Q then 1 else 0) := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ, dl]

theorem sum_dl (c : Nat) (F : Fn) : ∀ l : List Nat,
    (l.map fun j => dl (decide (c < F j)) (decide (c < j))).sum =
      ((l.map F).countP (fun x => decide (c < x)) : Int) - (l.countP (fun x => decide (c < x)) : Int) := by
  intro l
  induction l with
  | nil => simp
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.countP_cons, dl_decide]
    by_cases h1 : c < F x <;> by_cases h2 : c < x <;>
      simp only [h1, h2, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true] <;> push_cast <;> omega

theorem seg_range {α : Type} (F : Nat → α) : ∀ n, seg F 0 n = (List.range n).map F := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [seg_snoc, ih, List.range_succ, List.map_append]; simp

/-- The column sums of rows with `d` counts `F j` and `e` counts `j`. -/
theorem colsum_tg (w : Nat) (Vf F ρf : Fn) (μ : Nat) (c : Nat) (hc : c < w) :
    colsum c (seg (fun j => tg μ (Vf j) (F j) j (ρf j) 0 w) 0 (w + 1)) =
      (((List.range (w + 1)).map F).countP (fun x => decide (c < x)) : Int) -
        ((List.range (w + 1)).countP (fun x => decide (c < x)) : Int) := by
  rw [← sum_dl c F (List.range (w + 1)), colsum, seg_range, List.map_map]
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Function.comp]
  have hl : c < (tg μ (Vf j) (F j) j (ρf j) 0 w).length := by simp [tg]; exact hc
  rw [getD_lt _ c hl]
  unfold tg at hl ⊢
  rw [getElem_seg]
  simp [grp]

/-- All columns balanced iff the counts `F 0, …, F w` are `0, …, w` in some order. -/
theorem cols_iff (w : Nat) (Vf F ρf : Fn) (μ : Nat) (hF : ∀ j, j ≤ w → F j ≤ w) :
    (∀ c, c < w → colsum c (seg (fun j => tg μ (Vf j) (F j) j (ρf j) 0 w) 0 (w + 1)) = 0) ↔
      ((List.range (w + 1)).map F).Perm (List.range (w + 1)) := by
  constructor
  · intro h
    refine perm_of_countP w _ _ (by simp) (fun x hx => ?_) (fun x hx => ?_) (fun c hc => ?_)
    · simp only [List.mem_map, List.mem_range] at hx
      obtain ⟨j, hj, rfl⟩ := hx; exact hF j (by omega)
    · simp only [List.mem_range] at hx; omega
    · have := h c hc; rw [colsum_tg w Vf F ρf μ c hc] at this; omega
  · intro h c hc
    rw [colsum_tg w Vf F ρf μ c hc, countP_perm _ _ h c]
    omega

/-- A sublist argument: a duplicate-free list inside another one of the same length is a
permutation of it. -/
theorem nodup_perm : ∀ (l m : List Nat), l.Nodup → m.Nodup → (∀ x ∈ l, x ∈ m) → l.length = m.length → l.Perm m := by
  intro l
  induction l with
  | nil => intro m _ _ _ h; rw [List.eq_nil_of_length_eq_zero h.symm]
  | cons x l ih =>
    intro m hl hm hsub hlen
    have hx : x ∈ m := hsub x (by simp)
    obtain ⟨hxl, hl'⟩ := List.nodup_cons.1 hl
    have h1 := ih (m.erase x) hl' (hm.erase x) (fun y hy => (List.mem_erase_of_ne (by
      intro e; subst e; exact hxl hy)).2 (hsub y (by simp [hy])))
      (by rw [List.length_erase_of_mem hx]; simp at hlen; omega)
    exact (h1.cons x).trans (List.perm_cons_erase hx).symm

theorem nodup_map_range (n : Nat) (F : Fn) :
    ((List.range n).map F).Nodup ↔ ∀ i j, i < j → j < n → F i ≠ F j := by
  unfold List.Nodup
  rw [List.pairwise_map, List.pairwise_iff_getElem]
  constructor
  · intro h i j hij hjn
    have := h i j (by simp; omega) (by simp; omega) hij
    simpa using this
  · intro h i j hi hj hij
    simp only [List.getElem_range]
    exact h i j hij (by simpa using hj)

theorem perm_range_iff (n : Nat) (F : Fn) :
    ((List.range n).map F).Perm (List.range n) ↔ (∀ i, i < n → F i < n) ∧ ∀ i j, i < j → j < n → F i ≠ F j := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, (nodup_map_range n F).1 (h.nodup_iff.2 List.nodup_range)⟩
    have : F i ∈ (List.range n).map F := List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩
    exact List.mem_range.1 (h.mem_iff.1 this)
  · rintro ⟨h1, h2⟩
    refine nodup_perm _ _ ((nodup_map_range n F).2 h2) List.nodup_range (fun x hx => ?_) (by simp)
    simp only [List.mem_map, List.mem_range] at hx ⊢
    obtain ⟨i, hi, rfl⟩ := hx; exact h1 i hi

/-- The difference counts: `0` at the root, `|L i - L (i - r i)|` at vertex `i`. -/
def Dg (w : Nat) (Vf ρf : Fn) : Fn := fun j => if j = 0 then 0 else ham w (Vf j) (Vf (j - ρf j))

/-- The labeling `Vf` of the tree with parent offsets `ρf` passes both checks. -/
def Good (w : Nat) (Vf ρf : Fn) : Prop :=
  ((List.range (w + 1)).map Vf).Perm (List.range (w + 1)) ∧
    ((List.range (w + 1)).map (Dg w Vf ρf)).Perm (List.range (w + 1))

theorem good_iff (w : Nat) (Vf ρf : Fn) (hρ : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j) :
    Good w Vf ρf ↔ ZC.IsGraceful (w + 1) (fun j => j - ρf j) Vf := by
  unfold Good ZC.IsGraceful
  rw [perm_range_iff, perm_range_iff]
  constructor
  · rintro ⟨⟨hv1, hv2⟩, -, hd2⟩
    refine ⟨hv1, fun i j hi hj e => ?_, fun i j hi1 hi hj1 hj e => ?_⟩
    · rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd e (hv2 i j h hj)
      · exact h
      · exact absurd e.symm (hv2 j i h hi)
    · have hvi := hv1 i hi; have hvi' := hv1 (i - ρf i) (by omega)
      have hvj := hv1 j hj; have hvj' := hv1 (j - ρf j) (by omega)
      have hD : ∀ k, 1 ≤ k → k ≤ w → Dg w Vf ρf k = max (Vf k) (Vf (k - ρf k)) - min (Vf k) (Vf (k - ρf k)) := by
        intro k hk1 hk2
        have := hv1 k (by omega); have := hv1 (k - ρf k) (by omega)
        simp only [Dg, show k ≠ 0 by omega, ite_false, ham]; omega
      rcases Nat.lt_trichotomy i j with h | h | h
      · exact absurd (by rw [hD i hi1 (by omega), hD j hj1 (by omega)]; exact e) (hd2 i j h hj)
      · exact h
      · exact absurd (by rw [hD i hi1 (by omega), hD j hj1 (by omega)]; exact e.symm) (hd2 j i h hi)
  · rintro ⟨hv1, hv2, hd⟩
    have hD : ∀ k, 1 ≤ k → k ≤ w → Dg w Vf ρf k = max (Vf k) (Vf (k - ρf k)) - min (Vf k) (Vf (k - ρf k)) := by
      intro k hk1 hk2
      have := hv1 k (by omega); have := hv1 (k - ρf k) (by omega)
      simp only [Dg, show k ≠ 0 by omega, ite_false, ham]; omega
    refine ⟨⟨hv1, fun i j h hj e => absurd (hv2 i j (by omega) hj e) (by omega)⟩, ⟨fun i hi => ?_, fun i j h hj e => ?_⟩⟩
    · rcases Nat.eq_zero_or_pos i with rfl | hi1
      · simp [Dg]
      · rw [hD i hi1 (by omega)]; have := hv1 i hi; have := hv1 (i - ρf i) (by omega); omega
    · have hne : ∀ k, 1 ≤ k → k ≤ w → Vf k ≠ Vf (k - ρf k) := fun k hk1 hk2 e =>
        absurd (hv2 k (k - ρf k) (by omega) (by omega) e) (by have := hρ k hk1 hk2; omega)
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · rw [show Dg w Vf ρf 0 = 0 by simp [Dg]] at e
        rw [hD j (by omega) (by omega)] at e
        have := hne j (by omega) (by omega); omega
      · rw [hD i hi1 (by omega), hD j (by omega) (by omega)] at e
        exact absurd (hd i j hi1 (by omega) (by omega) hj e) (by omega)

/-! ## One candidate: both checks -/

theorem map_seg {α β : Type} (F : Nat → α) (g : α → β) : ∀ n k, (seg F k n).map g = seg (fun j => g (F j)) k n := by
  intro n
  induction n with
  | zero => intro k; rfl
  | succ n ih => intro k; rw [seg_succ, seg_succ, List.map_cons, ih]

theorem mk_zero (l : List Gp) : mk 0 l = l := by simp [mk]

theorem RowP_pj {w V ε ρ : Nat} {l l' : List Gp} (h : l.map pj = l'.map pj) (hl : RowP w V ε ρ l) :
    RowP w V ε ρ l' := by
  have hlen : l.length = l'.length := by simpa using congrArg List.length h
  refine ⟨hlen ▸ hl.1, fun i hi => ?_⟩
  have := congrArg (fun m => m[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hlen ▸ hi : i < l.length),
    Option.map_some, Option.some.injEq] at this
  rw [← this]; exact hl.2 i _

/-- A row of counts, as a list of groups. -/
def tgRows (w : Nat) (Vf F ρf : Fn) : List (List Gp) := seg (fun j => tg 0 (Vf j) (F j) j (ρf j) 0 w) 0 (w + 1)

theorem getElem_tgRows (w : Nat) (Vf F ρf : Fn) (j : Nat) (h : j < (tgRows w Vf F ρf).length) :
    (tgRows w Vf F ρf)[j] = tg 0 (Vf j) (F j) j (ρf j) 0 w := by
  have := getElem_seg (fun j => tg 0 (Vf j) (F j) j (ρf j) 0 w) (w + 1) 0 j h
  simp only [Nat.zero_add] at this; exact this

theorem getElem_tg (μ V δ ε ρ n i : Nat) (h : i < (tg μ V δ ε ρ 0 n).length) :
    (tg μ V δ ε ρ 0 n)[i] = grp μ V δ ε ρ i := by
  have := getElem_seg (grp μ V δ ε ρ) n 0 i h
  simp only [Nat.zero_add] at this; exact this

theorem RowP_tgRows (w : Nat) (Vf F ρf : Fn) (j : Nat) (h : j < (tgRows w Vf F ρf).length) :
    RowP w (Vf j) j (ρf j) (tgRows w Vf F ρf)[j] := by
  rw [getElem_tgRows]; exact RowP_tg 0 (Vf j) (F j) j (ρf j) w

theorem Rep_of_pj (w : Nat) (Vf F ρf : Fn) (A : List Row)
    (h : A.map (fun x => x.2.map pj) = (tgRows w Vf F ρf).map (·.map pj)) : Rep w Vf ρf A := by
  have hlen : A.length = w + 1 := by simpa [tgRows] using congrArg List.length h
  refine ⟨hlen, fun j hj => ?_⟩
  have := congrArg (fun m => m[j]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (show j < (tgRows w Vf F ρf).length by simp [tgRows]; omega),
    Option.map_some, Option.some.injEq] at this
  exact RowP_pj this.symm (RowP_tgRows w Vf F ρf j _)

theorem Rep_caG (w : Nat) (Vf ρf : Fn) (rows : List Row) (h : Rep w Vf ρf rows) :
    rows.map (fun x => x.2.map caG') = tgRows w Vf Vf ρf := by
  refine List.ext_getElem (by simp [tgRows, h.1]) fun j h1 h2 => ?_
  have hr := h.2 j (by simpa using h1)
  simp only [List.getElem_map]
  rw [getElem_tgRows]
  refine List.ext_getElem (by simp [hr.1, tg]) fun i i1 i2 => ?_
  rw [getElem_tg]
  simp only [List.getElem_map]
  have hp := hr.2 i (by simpa using i1)
  simp only [pj, Prod.mk.injEq] at hp
  simp [caG', grp, hp.1, hp.2.1, hp.2.2]

theorem tgRows_clG (w : Nat) (Vf F ρf : Fn) (j : Nat) :
    (tg 0 (Vf j) (F j) j (ρf j) 0 w).map clG' = tg 0 (Vf j) 0 j (ρf j) 0 w := by
  unfold tg; rw [map_seg]; exact seg_congr _ _ _ _ fun i _ _ => by simp [clG', grp]

/-- At a candidate: `CA` next, any mode. -/
def CAc (w : Nat) (x : Bool) (rows : List Row) : ZC :=
  hdR QGraceful.«CAn» [1] (cv x :: (List.replicate w 3 ++ mt rows))

theorem candStep (w : Nat) (hw : 1 ≤ w) (Vf ρf : Fn) (hV : ∀ k, k ≤ w → Vf k ≤ w)
    (hρ : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j) (rows : List Row) (hR : Rep w Vf ρf rows) (x : Bool) :
    (Good w Vf ρf → ∃ A f l, A.length = w ∧ Rep w (fun _ => 0) ρf (A ++ [(f, l)]) ∧
      LL.Reach (CAc w x rows) (TIc (List.replicate (w + 1) 3) A (f, l) [])) ∧
    (¬ Good w Vf ρf → ∃ T y A f l, W23 T ∧ A.length = w ∧ Rep w Vf ρf (A ++ [(f, l)]) ∧
      LL.Reach (CAc w x rows) (NLc T (cv y :: List.replicate w 3) A (f, l) [])) := by
  have hne : rows ≠ [] := by intro h; have := hR.1; simp [h] at this
  obtain ⟨B, z, hBz⟩ : ∃ B z, rows = B ++ [z] :=
    ⟨rows.dropLast, rows.getLast hne, (List.dropLast_concat_getLast hne).symm⟩
  -- the candidate, then the labels' sweep
  have hca : LL.Reach (CAc w x rows) (SC 0 (cv false :: List.replicate w 3) (swRows 0 (tgRows w Vf Vf ρf))) := by
    have := caPhase x w B z.1 z.2
    rw [← hBz] at this
    unfold CAc SC
    have e : rows.map caR = swRows 0 (tgRows w Vf Vf ρf) := by
      rw [← Rep_caG w Vf ρf rows hR, swRows, List.map_map]; simp [caR, mk_zero]
    rw [← e]; simpa [Tenc] using this
  obtain ⟨l0, l1, R', hls⟩ : ∃ l0 l1 R', tgRows w Vf Vf ρf = l0 :: l1 :: R' :=
    ⟨_, _, _, by unfold tgRows; rw [show w + 1 = (w - 1) + 1 + 1 by omega, seg_succ, seg_succ]⟩
  have hr : ∀ F : Fn, ∀ l ∈ tgRows w Vf F ρf, l.length = w ∧ ∀ g ∈ l, g.m = false := by
    intro F l hl
    obtain ⟨j, -, -, rfl⟩ := mem_seg _ _ _ _ hl
    refine ⟨by simp [tg], fun g hg => ?_⟩
    obtain ⟨i, -, -, rfl⟩ := mem_seg _ _ _ _ hg
    simp [grp]
  have hsw0 := sweep false w l0 l1 R' (hls ▸ hr Vf) w 0 (by omega)
  rw [← hls] at hsw0
  have hVperm := cols_iff w Vf Vf ρf 0 hV
  have hNL : ∀ (F : Fn) (y : Bool) (c : ZC), NLo (cv y :: List.replicate w 3) (tgRows w Vf F ρf) c →
      LL.Reach (CAc w x rows) c → ∃ T y A f l, W23 T ∧ A.length = w ∧ Rep w Vf ρf (A ++ [(f, l)]) ∧
        LL.Reach (CAc w x rows) (NLc T (cv y :: List.replicate w 3) A (f, l) []) := by
    rintro F y c ⟨T, A, f, l, hT, rfl, hpj⟩ hreach
    have hRep := Rep_of_pj w Vf F ρf _ hpj
    exact ⟨T, y, A, f, l, hT, by have := hRep.1; simp at this; omega, hRep, hreach⟩
  by_cases h0' : ¬ ((List.range (w + 1)).map Vf).Perm (List.range (w + 1))
  · have h0 := h0'
    refine ⟨fun hg => absurd hg.1 h0, fun _ => ?_⟩
    have : ∃ c', 0 ≤ c' ∧ c' < w ∧ colsum c' (tgRows w Vf Vf ρf) ≠ 0 := by
      refine Classical.byContradiction fun hc => h0 (hVperm.1 fun c hc' => ?_)
      exact Classical.byContradiction fun hne => hc ⟨c, Nat.zero_le _, hc', hne⟩
    obtain ⟨y, hy, hreach⟩ := hsw0.2 this
    exact hNL Vf false y hy (hca.trans hreach)
  -- the labels pass: clear, the differences, the differences' sweep
  have h0 := Classical.not_not.1 h0'
  have h1 := hca.trans (hsw0.1 fun c _ hc => hVperm.2 h0 c hc)
  have h2 := clPhase w l0 l1 R'
  obtain ⟨D, hD⟩ : ∃ D, D = Dg w Vf ρf := ⟨_, rfl⟩
  have hDw : ∀ j, j ≤ w → D j ≤ w := by
    intro j _; rw [hD]; unfold Dg ham; split <;> omega
  have hseg : tgRows w Vf Vf ρf = seg (fun j => tg 0 (Vf j) (Vf j) j (ρf j) 0 w) 0 (w + 1) := rfl
  rw [hseg, show w + 1 = (w - 1) + 1 + 1 by omega, seg_succ, seg_succ] at hls
  obtain ⟨rfl, rfl, rfl⟩ : _ ∧ _ ∧ _ := by
    simp only [List.cons.injEq] at hls; exact ⟨hls.1.symm, hls.2.1.symm, hls.2.2.symm⟩
  have h3 := dlLoop w Vf D ρf hρ (fun j h1 h2 => by rw [hD]; simp [Dg, show j ≠ 0 by omega]) (w - 1) 1
    (by omega) (Nat.le_refl _)
  have h4 : LL.Reach (CAc w x rows)
      (hdR QGraceful.«SWn» [1] (List.replicate (w + 1) 3 ++ mt (seg (abR Vf D ρf w) 0 (w + 1)))) := by
    refine (h1.trans h2).trans (LTM.Reach.trans ?_ h3)
    unfold DLc
    rw [map_seg, tgRows_clG, tgRows_clG]
    have hD0 : D 0 = 0 := by rw [hD]; simp [Dg]
    have e4 : seg (fun j => (false, (tg 0 (Vf j) (Vf j) j (ρf j) 0 w).map clG')) (0 + 1 + 1) (w - 1) =
        seg (abR Vf (fun _ => 0) ρf w) (1 + 1) (w - 1) := seg_congr _ _ _ _ fun j _ _ => by
      rw [tgRows_clG]; rfl
    simp only [Nat.zero_add] at e4
    simp only [Nat.zero_add, e4, seg_succ, seg_zero, mt_cons, mt_nil, abR, hD0, List.append_nil, cv_f,
      List.append_assoc, List.cons_append, List.nil_append]
    exact LTM.Reach.refl LL _
  have e5 : seg (abR Vf D ρf w) 0 (w + 1) = swRows 0 (tgRows w Vf D ρf) := by
    unfold tgRows swRows; rw [map_seg]; exact seg_congr _ _ _ _ fun j _ _ => by simp [abR, mk_zero]
  rw [e5, show List.replicate (w + 1) 3 = cv true :: List.replicate w 3 from rfl] at h4
  change LL.Reach (CAc w x rows) (SC 0 (cv true :: List.replicate w 3) (swRows 0 (tgRows w Vf D ρf))) at h4
  obtain ⟨m0, m1, M', hms⟩ : ∃ m0 m1 M', tgRows w Vf D ρf = m0 :: m1 :: M' :=
    ⟨_, _, _, by unfold tgRows; rw [show w + 1 = (w - 1) + 1 + 1 by omega, seg_succ, seg_succ]⟩
  have hsw1 := sweep true w m0 m1 M' (hms ▸ hr D) w 0 (by omega)
  rw [← hms] at hsw1
  have hDperm := cols_iff w Vf D ρf 0 hDw
  have hgood : Good w Vf ρf ↔ ((List.range (w + 1)).map D).Perm (List.range (w + 1)) := by
    rw [hD]; exact ⟨fun h => h.2, fun h => ⟨h0, h⟩⟩
  by_cases h5 : ((List.range (w + 1)).map D).Perm (List.range (w + 1))
  · refine ⟨fun _ => ?_, fun hg => absurd (hgood.2 h5) hg⟩
    have h6 := h4.trans (hsw1.1 fun c _ hc => hDperm.2 h5 c hc)
    obtain ⟨A, z, hAz, h7⟩ := grPhase w m0 m1 M'
    refine ⟨A, z.1, z.2, ?_, ?_, h6.trans h7⟩
    · have := congrArg List.length hAz
      have h8 := congrArg List.length hms
      simp [tgRows] at this h8; omega
    · have hRep : Rep w Vf ρf ((tgRows w Vf D ρf).map fun l => (false, l)) :=
        Rep_of_pj w Vf D ρf _ (by rw [List.map_map]; rfl)
      rw [show ((z.1, z.2) : Row) = z from rfl, hAz]
      refine ⟨by simpa [hms] using hRep.1, fun j hj => ?_⟩
      have := hRep.2 j (by simpa [hms] using hj)
      simp only [List.getElem_map, hms] at this ⊢
      cases j with
      | zero => exact (RowP_pj (mk_pj w m0).symm this).zv
      | succ j => simp only [List.getElem_cons_succ, List.getElem_map] at this ⊢
                  exact (RowP_pj (mk_pj w _).symm this).zv
  · refine ⟨fun hg => absurd (hgood.1 hg) h5, fun _ => ?_⟩
    have : ∃ c', 0 ≤ c' ∧ c' < w ∧ colsum c' (tgRows w Vf D ρf) ≠ 0 := by
      refine Classical.byContradiction fun hc => h5 (hDperm.1 fun c hc' => ?_)
      exact Classical.byContradiction fun hne => hc ⟨c, Nat.zero_le _, hc', hne⟩
    obtain ⟨y, hy, hreach⟩ := hsw1.2 this
    exact hNL D true y hy (h4.trans hreach)

/-! ## Odometer values -/

/-- The odometer's value, in mixed radix: digit `k` (`lo k ≤ f k ≤ hi k`) has `hi k - lo k + 1`
values, and digit `0` is the most significant. -/
def oval (hi lo f : Fn) : Nat → Nat
  | 0 => f 0 - lo 0
  | j + 1 => oval hi lo f j * (hi (j + 1) - lo (j + 1) + 1) + (f (j + 1) - lo (j + 1))

def otot (hi lo : Fn) : Nat → Nat
  | 0 => hi 0 - lo 0 + 1
  | j + 1 => otot hi lo j * (hi (j + 1) - lo (j + 1) + 1)

def OInv (hi lo f : Fn) (j : Nat) : Prop := ∀ k, k ≤ j → lo k ≤ f k ∧ f k ≤ hi k

theorem oval_congr (hi lo f g : Fn) : ∀ j, (∀ k, k ≤ j → f k = g k) → oval hi lo f j = oval hi lo g j := by
  intro j
  induction j with
  | zero => intro h; simp [oval, h 0 (Nat.le_refl _)]
  | succ j ih => intro h; simp only [oval]; rw [ih fun k hk => h k (by omega), h (j + 1) (Nat.le_refl _)]

theorem oval_lo (hi lo : Fn) : ∀ j, oval hi lo lo j = 0 := by
  intro j
  induction j with
  | zero => simp [oval]
  | succ j ih => simp [oval, ih]

theorem oval_lt (hi lo f : Fn) : ∀ j, OInv hi lo f j → oval hi lo f j < otot hi lo j := by
  intro j
  induction j with
  | zero => intro h; have := h 0 (Nat.le_refl _); simp only [oval, otot]; omega
  | succ j ih =>
    intro h
    have h1 := ih fun k hk => h k (by omega)
    have h2 := h (j + 1) (Nat.le_refl _)
    simp only [oval, otot]
    have := Nat.mul_le_mul_right (hi (j + 1) - lo (j + 1) + 1) (Nat.succ_le_of_lt h1)
    rw [Nat.succ_mul] at this
    omega

theorem osucc_some (hi lo f : Fn) : ∀ j g, OInv hi lo f j → osucc hi lo f j = some g →
    OInv hi lo g j ∧ oval hi lo g j = oval hi lo f j + 1 ∧ ∀ k, j < k → g k = lo k := by
  intro j
  induction j with
  | zero =>
    intro g h e
    have h0 := h 0 (Nat.le_refl _)
    simp only [osucc] at e
    split at e
    · cases e
      refine ⟨fun k hk => ?_, ?_, fun k hk => ?_⟩
      · obtain rfl : k = 0 := by omega
        simp [bump]; omega
      · simp [oval, bump]; omega
      · simp [bump]; omega
    · cases e
  | succ j ih =>
    intro g h e
    have h0 := h (j + 1) (Nat.le_refl _)
    simp only [osucc] at e
    split at e
    · cases e
      have e1 : oval hi lo (bump lo f (j + 1)) j = oval hi lo f j :=
        oval_congr _ _ _ _ j fun k hk => by simp [bump]; omega
      refine ⟨fun k hk => ?_, ?_, fun k hk => ?_⟩
      · by_cases hkj : k = j + 1
        · subst hkj; simp [bump]; omega
        · have := h k hk; simp [bump]; split <;> omega
      · simp only [oval, e1]; simp [bump]; omega
      · unfold bump; rw [if_neg (by omega), if_neg (by omega)]
    · rename_i hlt
      obtain ⟨hg, hv, hl⟩ := ih g (fun k hk => h k (by omega)) e
      have hf : f (j + 1) = hi (j + 1) := by omega
      have hg1 := hl (j + 1) (Nat.lt_add_one _)
      refine ⟨fun k hk => ?_, ?_, fun k hk => hl k (by omega)⟩
      · by_cases hkj : k = j + 1
        · subst hkj; rw [hg1]; omega
        · exact hg k (by omega)
      · simp only [oval, hv, hg1, hf, Nat.sub_self, Nat.add_zero, Nat.succ_mul]
        omega

theorem osucc_none (hi lo f : Fn) : ∀ j, OInv hi lo f j → osucc hi lo f j = none →
    oval hi lo f j + 1 = otot hi lo j := by
  intro j
  induction j with
  | zero =>
    intro h e
    have h0 := h 0 (Nat.le_refl _)
    simp only [osucc] at e
    split at e
    · cases e
    · simp only [oval, otot]; omega
  | succ j ih =>
    intro h e
    have h0 := h (j + 1) (Nat.le_refl _)
    simp only [osucc] at e
    split at e
    · cases e
    · have hv := ih (fun k hk => h k (by omega)) e
      have hf : f (j + 1) = hi (j + 1) := by omega
      simp only [oval, otot, hf, ← hv, Nat.succ_mul]
      omega

theorem divmod_eq (v d v' d' m : Nat) (hd : d < m) (hd' : d' < m) (e : v * m + d = v' * m + d') :
    v = v' ∧ d = d' := by
  have hm : 0 < m := by omega
  have e1 : (d + v * m) / m = (d' + v' * m) / m := by rw [Nat.add_comm d, Nat.add_comm d', e]
  have e2 : (d + v * m) % m = (d' + v' * m) % m := by rw [Nat.add_comm d, Nat.add_comm d', e]
  rw [Nat.add_mul_div_right _ _ hm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hd,
    Nat.div_eq_of_lt hd'] at e1
  rw [Nat.add_mul_mod_self_right, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd,
    Nat.mod_eq_of_lt hd'] at e2
  omega

theorem oval_inj (hi lo f g : Fn) : ∀ j, OInv hi lo f j → OInv hi lo g j → oval hi lo f j = oval hi lo g j →
    ∀ k, k ≤ j → f k = g k := by
  intro j
  induction j with
  | zero =>
    intro hf hg e k hk
    obtain rfl : k = 0 := by omega
    have := hf 0 (Nat.le_refl _); have := hg 0 (Nat.le_refl _)
    simp only [oval] at e; omega
  | succ j ih =>
    intro hf hg e k hk
    have a := hf (j + 1) (Nat.le_refl _); have b := hg (j + 1) (Nat.le_refl _)
    simp only [oval] at e
    obtain ⟨e1, e2⟩ := divmod_eq _ _ _ _ _ (by omega) (by omega) e
    by_cases hkj : k = j + 1
    · subst hkj; omega
    · exact ih (fun k hk => hf k (by omega)) (fun k hk => hg k (by omega)) e1 k (by omega)

/-- A search along an odometer: from `f`, reach `X` if some state at or after `f` satisfies `G`,
else `Y`. -/
theorem search (Inv : Fn → Prop) (val : Fn → Nat) (N : Nat) (G : Fn → Prop) (step : Fn → Option Fn)
    (X Y : Fn → Prop)
    (hlt : ∀ f, Inv f → val f < N)
    (hsome : ∀ f g, Inv f → step f = some g → Inv g ∧ val g = val f + 1)
    (hnone : ∀ f, Inv f → step f = none → val f + 1 = N)
    (hinj : ∀ f g, Inv f → Inv g → val f = val g → G f → G g)
    (hX : ∀ f, Inv f → G f → X f)
    (hXs : ∀ f g, Inv f → ¬ G f → step f = some g → X g → X f)
    (hYs : ∀ f g, Inv f → ¬ G f → step f = some g → Y g → Y f)
    (hYn : ∀ f, Inv f → ¬ G f → step f = none → Y f) :
    ∀ f, Inv f → ((∃ g, Inv g ∧ val f ≤ val g ∧ G g) → X f) ∧
      ((∀ g, Inv g → val f ≤ val g → ¬ G g) → Y f) := by
  suffices ∀ n f, Inv f → N - val f ≤ n → ((∃ g, Inv g ∧ val f ≤ val g ∧ G g) → X f) ∧
      ((∀ g, Inv g → val f ≤ val g → ¬ G g) → Y f) from fun f hf => this _ f hf (Nat.le_refl _)
  intro n
  induction n with
  | zero => intro f hf hn; have := hlt f hf; omega
  | succ n ih =>
    intro f hf hn
    by_cases hG : G f
    · exact ⟨fun _ => hX f hf hG, fun h => absurd hG (h f hf (Nat.le_refl _))⟩
    · cases e : step f with
      | none =>
        have hv := hnone f hf e
        refine ⟨fun ⟨g, hg, hfg, hGg⟩ => ?_, fun _ => hYn f hf hG e⟩
        have := hlt g hg
        exact absurd (hinj g f hg hf (by omega) hGg) hG
      | some g =>
        obtain ⟨hg, hv⟩ := hsome f g hf e
        have := ih g hg (by omega)
        refine ⟨fun ⟨g', hg', hfg', hGg'⟩ => hXs f g hf hG e (this.1 ⟨g', hg', ?_, hGg'⟩),
          fun h => hYs f g hf hG e (this.2 fun g' hg' hle => h g' hg' (by omega))⟩
        by_cases heq : val f = val g'
        · exact absurd (hinj g' f hg' hf heq.symm hGg') hG
        · omega

theorem Rep_congr (w : Nat) (V V' ρ ρ' : Fn) (rows : List Row) (hV : ∀ k, k ≤ w → V k = V' k)
    (hρ : ∀ k, k ≤ w → ρ k = ρ' k) (h : Rep w V ρ rows) : Rep w V' ρ' rows :=
  ⟨h.1, fun j hj => by
    have hj' : j ≤ w := by have := h.1; omega
    rw [← hV j hj', ← hρ j hj']; exact h.2 j hj⟩

theorem Good_congr (w : Nat) (f g ρ ρ' : Fn) (hf : ∀ k, k ≤ w → f k = g k) (hρ : ∀ k, k ≤ w → ρ k = ρ' k)
    (hG : Good w f ρ) : Good w g ρ' := by
  have e1 : (List.range (w + 1)).map f = (List.range (w + 1)).map g :=
    List.map_congr_left fun k hk => hf k (by simp at hk; omega)
  have e2 : (List.range (w + 1)).map (Dg w f ρ) = (List.range (w + 1)).map (Dg w g ρ') :=
    List.map_congr_left fun k hk => by
      simp at hk; simp only [Dg]; rw [hρ k (by omega), hf k (by omega), hf (k - ρ' k) (by omega)]
  exact ⟨e1 ▸ hG.1, e2 ▸ hG.2⟩

theorem osucc_lo (hi lo lo' f : Fn) (h : ∀ k, 0 < k → lo k = lo' k) : ∀ j, osucc hi lo f j = osucc hi lo' f j := by
  have hb : ∀ j, bump lo f j = bump lo' f j := fun j => funext fun k => by
    unfold bump; split
    · rfl
    · split
      · rfl
      · exact h k (by omega)
  intro j
  induction j with
  | zero => simp only [osucc, hb]
  | succ j ih => simp only [osucc, hb, ih]

/-! ## The labelings of one tree -/

/-- From candidate `Vf`: the first graceful labeling at or after it, else a halt. -/
def LX (w : Nat) (ρf Vf : Fn) : Prop := ∀ x rows, Rep w Vf ρf rows → ∃ A a l, A.length = w ∧
  Rep w (fun _ => 0) ρf (A ++ [(a, l)]) ∧ LL.Reach (CAc w x rows) (TIc (List.replicate (w + 1) 3) A (a, l) [])

def LY (w : Nat) (ρf Vf : Fn) : Prop := ∀ x rows, Rep w Vf ρf rows →
  ∃ L R, LL.Reach (CAc w x rows) (hdR QGraceful.«NZ0e» L (2 :: R))

theorem w23_N (y : Bool) (w : Nat) : W23 (cv y :: List.replicate w 3) := by
  intro a ha
  simp only [List.mem_cons, List.mem_replicate] at ha
  rcases ha with rfl | ⟨-, rfl⟩
  · cases y <;> simp [S23, cv]
  · simp [S23]

theorem labNext (w : Nat) (hw : 1 ≤ w) (ρf Vf g : Fn) (hV : OInv (fun _ => w) (fun _ => 0) Vf w)
    (hρ : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j) (hG : ¬ Good w Vf ρf) (x : Bool) (rows : List Row)
    (hR : Rep w Vf ρf rows) :
    (osucc (fun _ => w) (fun _ => 0) Vf w = some g →
      ∃ y rows', Rep w g ρf rows' ∧ LL.Reach (CAc w x rows) (CAc w y rows')) ∧
    (osucc (fun _ => w) (fun _ => 0) Vf w = none →
      ∃ L R, LL.Reach (CAc w x rows) (hdR QGraceful.«NZ0e» L (2 :: R))) := by
  have hV' : ∀ k, k ≤ w → Vf k ≤ w := fun k hk => (hV k hk).2
  obtain ⟨T, y, A, a, l, hT, hA, hR', h1⟩ := (candStep w hw Vf ρf hV' hρ rows hR x).2 hG
  have h2 := nlRun w hw (cv y :: List.replicate w 3) (w23_N y w) Vf ρf hV' w (Nat.le_refl _) T A a l [] hT hA
    (Rep_congr w _ _ _ _ _ (fun k hk => by simp [hk]) (fun _ _ => rfl) hR') (fun k h1 h2 => by omega)
  refine ⟨fun e => ?_, fun e => ?_⟩
  · obtain ⟨rows', hr, h3⟩ := h2.1 g e
    exact ⟨y, rows', hr, h1.trans h3⟩
  · obtain ⟨L, R, h3⟩ := h2.2 e
    exact ⟨L, R, h1.trans h3⟩

theorem labLoop (w : Nat) (hw : 1 ≤ w) (ρf : Fn) (hρ : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j) :
    ∀ f, OInv (fun _ => w) (fun _ => 0) f w →
      ((∃ g, OInv (fun _ => w) (fun _ => 0) g w ∧ oval (fun _ => w) (fun _ => 0) f w ≤
          oval (fun _ => w) (fun _ => 0) g w ∧ Good w g ρf) → LX w ρf f) ∧
      ((∀ g, OInv (fun _ => w) (fun _ => 0) g w → oval (fun _ => w) (fun _ => 0) f w ≤
          oval (fun _ => w) (fun _ => 0) g w → ¬ Good w g ρf) → LY w ρf f) :=
  search (fun f => OInv (fun _ => w) (fun _ => 0) f w) (fun f => oval (fun _ => w) (fun _ => 0) f w)
    (otot (fun _ => w) (fun _ => 0) w) (fun f => Good w f ρf) (fun f => osucc (fun _ => w) (fun _ => 0) f w)
    (LX w ρf) (LY w ρf)
    (fun f hf => oval_lt _ _ f w hf)
    (fun f g hf e => let h := osucc_some _ _ f w g hf e; ⟨h.1, h.2.1⟩)
    (fun f hf e => osucc_none _ _ f w hf e)
    (fun f g hf hg e hG => Good_congr w f g ρf ρf (oval_inj _ _ f g w hf hg e) (fun _ _ => rfl) hG)
    (fun f hf hG x rows hR => (candStep w hw f ρf (fun k hk => (hf k hk).2) hρ rows hR x).1 hG)
    (fun f g hf hG e hX x rows hR => by
      obtain ⟨y, rows', hr, h⟩ := (labNext w hw ρf f g hf hρ hG x rows hR).1 e
      obtain ⟨A, a, l, hA, hR', h'⟩ := hX y rows' hr
      exact ⟨A, a, l, hA, hR', h.trans h'⟩)
    (fun f g hf hG e hY x rows hR => by
      obtain ⟨y, rows', hr, h⟩ := (labNext w hw ρf f g hf hρ hG x rows hR).1 e
      obtain ⟨L, R, h'⟩ := hY y rows' hr
      exact ⟨L, R, h.trans h'⟩)
    (fun f hf hG e x rows hR => (labNext w hw ρf f f hf hρ hG x rows hR).2 e)

/-! ## All the trees of one size -/

def TX (w : Nat) (ρf : Fn) : Prop := ∀ x rows, Rep w (fun _ => 0) ρf rows →
  ∃ L R, LL.Reach (CAc w x rows) (hdR QGraceful.«NZ0e» L (2 :: R))

def TY (w : Nat) (ρf : Fn) : Prop := ∀ x rows, Rep w (fun _ => 0) ρf rows →
  LL.Reach (CAc w x rows) (hdR QGraceful.«BA» (1 :: List.replicate (w + 1) 3 ++ [3]) [])

/-- The tree `ρf` has no graceful labeling. -/
def Bad (w : Nat) (ρf : Fn) : Prop := ¬ ∃ L, OInv (fun _ => w) (fun _ => 0) L w ∧ Good w L ρf

theorem labStart (w : Nat) (hw : 1 ≤ w) (ρf : Fn) (hρ : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j) :
    (¬ Bad w ρf → LX w ρf (fun _ => 0)) ∧ (Bad w ρf → LY w ρf (fun _ => 0)) := by
  have h := labLoop w hw ρf hρ (fun _ => 0) (fun k _ => ⟨Nat.le_refl _, Nat.zero_le _⟩)
  rw [oval_lo] at h
  refine ⟨fun hb => h.1 ?_, fun hb => h.2 fun g hg _ hG => hb ⟨g, hg, hG⟩⟩
  obtain ⟨L, hL, hG⟩ := Classical.not_not.1 hb
  exact ⟨L, hL, Nat.zero_le _, hG⟩

theorem treeNext (w : Nat) (hw : 1 ≤ w) (ρf : Fn) (hρ : OInv (fun k => k) (fun k => min k 1) ρf w) :
    ∀ x rows, Rep w (fun _ => 0) ρf rows → ¬ Bad w ρf →
      (∀ g, osucc (fun k => k) (fun _ => 1) ρf w = some g →
        ∃ rows', Rep w (fun _ => 0) g rows' ∧ LL.Reach (CAc w x rows) (CAc w true rows')) ∧
      (osucc (fun k => k) (fun _ => 1) ρf w = none →
        LL.Reach (CAc w x rows) (hdR QGraceful.«BA» (1 :: List.replicate (w + 1) 3 ++ [3]) [])) := by
  intro x rows hR hb
  have hρ' : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j := fun j h1 h2 => by
    have := hρ j h2; simp only [Nat.min_def] at this; split at this <;> omega
  obtain ⟨A, a, l, hA, hR', h1⟩ := (labStart w hw ρf hρ').1 hb x rows hR
  have h2 := tiRun w hw ρf (fun k hk => (hρ k hk).2) w (Nat.le_refl _) A a l [] hA
    (Rep_congr w _ _ _ _ _ (fun _ _ => rfl) (fun k hk => by simp [hk]) hR') (fun k h1 h2 => by omega)
  refine ⟨fun g e => ?_, fun e => h1.trans (h2.2 e)⟩
  obtain ⟨rows', hr, h3⟩ := h2.1 g e
  exact ⟨rows', hr, h1.trans h3⟩

theorem treeLoop (w : Nat) (hw : 1 ≤ w) :
    ∀ f, OInv (fun k => k) (fun k => min k 1) f w →
      ((∃ g, OInv (fun k => k) (fun k => min k 1) g w ∧ oval (fun k => k) (fun k => min k 1) f w ≤
          oval (fun k => k) (fun k => min k 1) g w ∧ Bad w g) → TX w f) ∧
      ((∀ g, OInv (fun k => k) (fun k => min k 1) g w → oval (fun k => k) (fun k => min k 1) f w ≤
          oval (fun k => k) (fun k => min k 1) g w → ¬ Bad w g) → TY w f) := by
  have hst : ∀ f, osucc (fun k => k) (fun _ => 1) f w = osucc (fun k => k) (fun k => min k 1) f w :=
    fun f => osucc_lo _ _ _ f (fun k hk => by simp [Nat.min_def]; omega) w
  exact search (fun f => OInv (fun k => k) (fun k => min k 1) f w) (fun f => oval (fun k => k) (fun k => min k 1) f w)
    (otot (fun k => k) (fun k => min k 1) w) (Bad w) (fun f => osucc (fun k => k) (fun _ => 1) f w)
    (TX w) (TY w)
    (fun f hf => oval_lt _ _ f w hf)
    (fun f g hf e => by rw [hst] at e; exact let h := osucc_some _ _ f w g hf e; ⟨h.1, h.2.1⟩)
    (fun f hf e => by rw [hst] at e; exact osucc_none _ _ f w hf e)
    (fun f g hf hg e hB ⟨L, hL, hG⟩ => hB ⟨L, hL, Good_congr w L L g f (fun _ _ => rfl)
      (fun k hk => (oval_inj _ _ f g w hf hg e k hk).symm) hG⟩)
    (fun f hf hB x rows hR => (labStart w hw f (fun j h1 h2 => by
      have := hf j h2; simp only [Nat.min_def] at this; split at this <;> omega)).2 hB x rows hR)
    (fun f g hf hB e hX x rows hR => by
      obtain ⟨rows', hr, h⟩ := (treeNext w hw f hf x rows hR hB).1 g e
      exact let ⟨L, R, h'⟩ := hX true rows' hr; ⟨L, R, h.trans h'⟩)
    (fun f g hf hB e hY x rows hR => by
      obtain ⟨rows', hr, h⟩ := (treeNext w hw f hf x rows hR hB).1 g e
      exact h.trans (hY true rows' hr))
    (fun f hf hB e x rows hR => (treeNext w hw f hf x rows hR hB).2 e)

/-! ## The conjecture, size by size -/

/-- Every tree on `n` vertices has a graceful labeling. -/
def GR (n : Nat) : Prop := ∀ p, ZC.IsTree n p → ∃ L, ZC.IsGraceful n p L

theorem isGraceful_congr (n : Nat) (p p' L : Fn) (h : ∀ i, 0 < i → i < n → p i = p' i)
    (hg : ZC.IsGraceful n p L) : ZC.IsGraceful n p' L :=
  ⟨hg.1, hg.2.1, fun i j hi hin hj hjn e =>
    hg.2.2 i j hi hin hj hjn (by rw [h i hi hin, h j hj hjn]; exact e)⟩

theorem tinv_valid (w : Nat) (ρf : Fn) (hρ : OInv (fun k => k) (fun k => min k 1) ρf w) :
    ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j := fun j h1 h2 => by
  have := hρ j h2; simp only [Nat.min_def] at this; split at this <;> omega

theorem bad_iff (w : Nat) (ρf : Fn) (hρ : ∀ j, 1 ≤ j → j ≤ w → 1 ≤ ρf j ∧ ρf j ≤ j) :
    Bad w ρf ↔ ¬ ∃ L, ZC.IsGraceful (w + 1) (fun j => j - ρf j) L :=
  not_congr ⟨fun ⟨L, _, hG⟩ => ⟨L, (good_iff w L ρf hρ).1 hG⟩, fun ⟨L, hL⟩ =>
    ⟨L, fun k hk => ⟨Nat.zero_le _, by have := hL.1 k (by omega); show L k ≤ w; omega⟩, (good_iff w L ρf hρ).2 hL⟩⟩

theorem gr_iff (w : Nat) : GR (w + 1) ↔ ∀ ρf, OInv (fun k => k) (fun k => min k 1) ρf w → ¬ Bad w ρf := by
  constructor
  · intro h ρf hρ
    have hv := tinv_valid w ρf hρ
    rw [bad_iff w ρf hv, Classical.not_not]
    exact h _ fun i hi hin => by have := hv i hi (by omega); omega
  · intro h p hp
    have hρ : OInv (fun k => k) (fun k => min k 1) (fun j => j - p j) w := fun k hk => by
      by_cases k0 : k = 0
      · subst k0; simp
      · have := hp k (by omega) (by omega); simp only [Nat.min_def]; split <;> omega
    have := h _ hρ
    rw [bad_iff w _ (tinv_valid w _ hρ), Classical.not_not] at this
    obtain ⟨L, hL⟩ := this
    exact ⟨L, isGraceful_congr _ _ _ _ (fun i hi hin => by
      have := hp i hi hin; show i - (i - p i) = p i; omega) hL⟩

theorem graceful_iff : ZC.Graceful ↔ ∀ k, GR (k + 2) := by
  refine ⟨fun h k => h (k + 2), fun h n => ?_⟩
  match n with
  | 0 => exact fun _ _ => ⟨fun _ => 0, fun i hi => absurd hi (Nat.not_lt_zero _),
      fun i _ hi => absurd hi (Nat.not_lt_zero _), fun i _ _ hi => absurd hi (Nat.not_lt_zero _)⟩
  | 1 => exact fun _ _ => ⟨fun _ => 0, fun _ _ => Nat.one_pos, fun i j hi hj _ => by omega,
      fun i _ hi hi1 => by omega⟩
  | k + 2 => exact h k

/-! ## The run -/

/-- A run of at least one step. -/
def Reach1 (c c' : ZC) : Prop := ∃ k, 0 < k ∧ LL.zrun k c = some c'

theorem Reach1.of {a b c : ZC} (h1 : LL.Reach a b) (hq : a.q ≠ b.q) (h2 : LL.Reach b c) : Reach1 a c := by
  obtain ⟨n, hn, e1⟩ := reach_pos h1 hq
  obtain ⟨m, e2⟩ := h2
  exact ⟨n + m, by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

/-- `n` vertices, from their start. -/
def cfgBA (n : Nat) : ZC := hdR QGraceful.«BA» (1 :: List.replicate n 3) []

theorem sizeStep (w : Nat) (hw : 1 ≤ w) :
    (GR (w + 1) → Reach1 (cfgBA (w + 1)) (cfgBA (w + 2))) ∧
    (¬ GR (w + 1) → ∃ L R, LL.Reach (cfgBA (w + 1)) (hdR QGraceful.«NZ0e» L (2 :: R))) := by
  obtain ⟨rows, hR, h0⟩ := build w hw
  have h := treeLoop w hw (fun k => min k 1) (fun k _ => ⟨Nat.le_refl _, Nat.min_le_left _ _⟩)
  rw [oval_lo] at h
  have e : hdR QGraceful.«CAn» [1] (List.replicate (w + 1) 3 ++ mt rows) = CAc w true rows := rfl
  rw [e] at h0
  refine ⟨fun hg => Reach1.of h0 (by show QGraceful.«BA» ≠ QGraceful.«CAn»; decide) ?_, fun hg => ?_⟩
  · have := h.2 (fun g hg' _ => (gr_iff w).1 hg g hg') true rows hR
    rw [List.cons_append, ← List.replicate_succ'] at this
    exact this
  · obtain ⟨ρf, hρ, hb⟩ : ∃ ρf, OInv (fun k => k) (fun k => min k 1) ρf w ∧ Bad w ρf :=
      Classical.byContradiction fun hc => hg ((gr_iff w).2 fun ρf hρ hb => hc ⟨ρf, hρ, hb⟩)
    obtain ⟨L, R, h1⟩ := h.1 ⟨ρf, hρ, Nat.zero_le _, hb⟩ true rows hR
    exact ⟨L, R, h0.trans h1⟩

/-- With every size before `k + 2` graceful, the machine reaches size `k + 2`. -/
theorem reachM : ∀ k, (∀ j, j < k → GR (j + 2)) → ∃ t, k ≤ t ∧ LL.zconf t = some (cfgBA (k + 2)) := by
  intro k
  induction k with
  | zero =>
    intro _
    obtain ⟨m, hm⟩ := init
    exact ⟨0 + m, Nat.zero_le _, (zconf_add LL 0 m rfl hm).1⟩
  | succ k ih =>
    intro hc
    obtain ⟨t, ht, h⟩ := ih fun j hj => hc j (by omega)
    obtain ⟨m, hm, e⟩ := (sizeStep (k + 1) (by omega)).1 (hc k (by omega))
    exact ⟨t + m, by omega, (zconf_add LL t m h e).1⟩

theorem haltAt (k : Nat) (hb : ∀ j, j < k → GR (j + 2)) (hk : ¬ GR (k + 2)) :
    ∃ t c, gracefulLogic.conf t = some c ∧ (c.q, c.tape c.head) ∈ gracefulHalt := by
  obtain ⟨t, -, h0⟩ := reachM k hb
  obtain ⟨L', R', m, hm⟩ := (sizeStep (k + 1) (by omega)).2 hk
  obtain ⟨c', hc', hrel⟩ := zconf_rel LL (t + m) _ (zconf_add LL t m h0 hm).1
  refine ⟨t + m, c', hc', ?_⟩
  have h1 : c'.q = QGraceful.«NZ0e» := by rw [hrel.q]; rfl
  have h2 : c'.tape c'.head = 2 := by
    have := hrel.R 0
    simp at this
    rw [this]
    rfl
  rw [h1, h2]
  decide

theorem haltOf : ∀ n, (∃ k ≤ n, ¬ GR (k + 2)) →
    ∃ t c, gracefulLogic.conf t = some c ∧ (c.q, c.tape c.head) ∈ gracefulHalt := by
  intro n
  induction n with
  | zero =>
    rintro ⟨k, hk, h⟩
    obtain rfl : k = 0 := by omega
    exact haltAt 0 (fun j hj => absurd hj (Nat.not_lt_zero _)) h
  | succ n ih =>
    rintro ⟨k, hk, h⟩
    by_cases h' : ∃ k' ≤ n, ¬ GR (k' + 2)
    · exact ih h'
    · have hk' : k = n + 1 := Nat.le_antisymm hk (Nat.not_lt.1 fun hlt => h' ⟨k, by omega, h⟩)
      subst hk'
      exact haltAt (n + 1) (fun j hj => Classical.byContradiction fun hc => h' ⟨j, by omega, hc⟩) h

end ZP.GT

/-- The graceful tree machine halts iff some tree has no graceful labeling. -/
theorem ZC.gracefulHalts_iff : ZC.Halts ZC.gracefulMachine ↔ ¬ ZC.Graceful := by
  refine ZP.graceful_halts_iff ZC.Graceful (fun hH k => ?_) (fun hH => ?_)
  · obtain ⟨t, hk, h⟩ := ZP.GT.reachM k fun j _ => ZP.GT.graceful_iff.1 hH j
    obtain ⟨y, hy⟩ := ZP.Cry.zconf_pre' _ k (t - k) _ (by rw [Nat.add_sub_cancel' hk]; exact h)
    obtain ⟨c, hc, -⟩ := ZP.zconf_rel _ k y hy
    exact ⟨c, hc⟩
  · have : ∃ k, ¬ ZP.GT.GR (k + 2) := Classical.byContradiction fun h =>
      hH (ZP.GT.graceful_iff.2 fun k => Classical.byContradiction fun hc => h ⟨k, hc⟩)
    obtain ⟨k, h⟩ := this
    exact ZP.GT.haltOf k ⟨k, Nat.le_refl _, h⟩
