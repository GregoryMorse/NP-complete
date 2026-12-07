module

public import ZP.Cryptid.ABCSeg
public import ZP.Cryptid.Singmaster

@[expose] public section

/-!
# The abc logical machine, phase by phase

`abcLogic` (`cryptids/abcrad.py`) keeps the composition `E = M 1^a M 1^b M` at the left of its
tape and works to its right. A round, from `lay a b` (state `A0`, head on the last unit of `b`):

* copy `a`, `b` and run subtractive Euclid on them; if `gcd(a, b) > 1`, erase and go on;
* `c := a + b`, `x := a b c`, then the radical: for `d = 2, 3, …`, while `d² | x`, `x := x / d`,
  until `d > x` (then `x = rad(abc)`);
* if `c > r = x`, the power loop: the `k`-th compare is `c^(k-1)` against `r^k`, each preceded
  by a beep; the first `c^(k-1) > r^k` boops and ends the round;
* the next composition: `(a + 1, b - 1)`, or `(1, a + 1)` after `b = 1`.

Every segment is from `ZP/Cryptid/ABCSeg.lean`. A segment `R2 c c'` runs through neither the beep
nor the boop state before `c'`; the beep and boop steps themselves are taken here.
-/

namespace ZP.AB

open ZP.Cry ZP.SM

local notation "O[" n "]" => List.replicate n 3
local notation "Z[" n "]" => List.replicate n 2
local notation "B[" n "]" => List.replicate n 0

abbrev LL : LTM := abcLogic

theorem R2.trans {a b c : ZC} (h1 : R2 a b) (h2 : R2 b c) : R2 a c :=
  ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem R2.refl (a : ZC) : R2 a a := ⟨LTM.Reach.refl _ a, LTM.Reach.refl _ a⟩

theorem R2.of_eq {a b : ZC} (h : a = b) : R2 a b := h ▸ R2.refl a

/-! ## Tape basics -/

theorem sapp_B (k : Nat) : sapp B[k] blank = blank := by
  induction k with
  | zero => rfl
  | succ k ih => show scons 0 (sapp B[k] blank) = blank; rw [ih, scons_blank]

theorem hdR_eq (q : Nat) (A R : List Nat) : hdR q A R = ⟨q, sapp A.reverse blank, sapp R blank⟩ := by
  show (⟨q, sapp (dL [A, R] [.blk 0 .id]) blank, sapp (dR [A, R] [.blk 1 .id]) blank⟩ : ZC) = _
  rw [dW_blk0, dW_blk1]

theorem hd_eq (q : Nat) (A R : List Nat) :
    hd q A R = ⟨q, stail (sapp A.reverse blank), scons (sapp A.reverse blank 0) (sapp R blank)⟩ := by
  show (⟨q, stail (sapp (dL [A, R] [.blk 0 .id]) blank),
    scons (sapp (dL [A, R] [.blk 0 .id]) blank 0) (sapp (dR [A, R] [.blk 1 .id]) blank)⟩ : ZC) = _
  rw [dW_blk0, dW_blk1]

theorem hdR_B (q k : Nat) (A R : List Nat) : hdR q A (R ++ B[k]) = hdR q A R := by
  rw [hdR_eq, hdR_eq, sapp_append, sapp_B]

theorem hd_B (q k : Nat) (A R : List Nat) : hd q A (R ++ B[k]) = hd q A R := by
  rw [hd_eq, hd_eq, sapp_append, sapp_B]

theorem hdR_Bl (q k : Nat) (A R : List Nat) : hdR q (B[k] ++ A) R = hdR q A R := by
  rw [hdR_eq, hdR_eq, List.reverse_append, List.reverse_replicate, sapp_append, sapp_B]

theorem hd_snoc (q : Nat) (A R : List Nat) (x : Nat) : hd q (A ++ [x]) R = hdR q A (x :: R) := by
  rw [hd_eq, hdR_eq]
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  rfl

theorem hd_blk {q : Nat} {X R L : List Nat} {w : Nat} (h1 : L.length = w) (h2 : ∀ b ∈ L, b = 0) :
    hd q (X ++ 1 :: L) R = hd q (X ++ 1 :: B[w]) R := by
  rw [List.eq_replicate_iff.2 ⟨h1, h2⟩]

/-! ## Quiet runs and runs with beeps -/

theorem zstepB : abcLogicB.zstep = abcLogic.zstep := rfl

theorem zallB (c : ZC) : ∀ n, zall abcLogicB c n = zall LL c n
  | 0 => rfl
  | n + 1 => by
    show (zall abcLogicB c n).bind abcLogicB.zstep = (zall LL c n).bind LL.zstep
    rw [zallB c n, zstepB]

/-- `c` runs `n` steps to `c'`, never in the beep or the boop state before `c'`. -/
def QR (c c' : ZC) : Prop :=
  ∃ n, zall LL c n = some c' ∧ ∀ j, j < n → ∃ y, zall LL c j = some y ∧ y.q ≠ abcLogic.beep ∧
    y.q ≠ abcLogicB.beep

theorem QR.of_R2 {c c' : ZC} (h : R2 c c') : QR c c' := by
  obtain ⟨n1, h1⟩ := h.1
  obtain ⟨n2, h2⟩ := h.2
  obtain ⟨e1, f1⟩ := zall_of_zrun _ _ _ _ h1
  obtain ⟨e2, f2⟩ := zall_of_zrun _ _ _ _ h2
  rw [zallB] at e2
  rcases Nat.le_total n1 n2 with l | l
  · refine ⟨n1, e1, fun j hj => ?_⟩
    obtain ⟨y, hy, hq⟩ := f1 j hj
    obtain ⟨y', hy', hq'⟩ := f2 j (by omega)
    rw [zallB, hy] at hy'
    cases hy'
    exact ⟨y, hy, hq, hq'⟩
  · refine ⟨n2, e2, fun j hj => ?_⟩
    obtain ⟨y, hy, hq⟩ := f1 j (by omega)
    obtain ⟨y', hy', hq'⟩ := f2 j hj
    rw [zallB, hy] at hy'
    cases hy'
    exact ⟨y, hy, hq, hq'⟩

/-- Whether the run from `c` is in the beep state after `j` steps. -/
def evz (c : ZC) (j : Nat) : Bool :=
  match zall LL c j with
  | some y => y.q == abcLogic.beep
  | none => false

/-- Beeps among the first `n` steps. -/
def cntz (c : ZC) (n : Nat) : Nat := ((List.range n).filter (evz c)).length

theorem cntz_succ (c : ZC) (n : Nat) : cntz c (n + 1) = cntz c n + (if evz c n then 1 else 0) := by
  unfold cntz
  rw [List.range_succ, List.filter_append, List.length_append]
  congr 1
  simp only [List.filter_cons, List.filter_nil]
  cases evz c n <;> rfl

theorem evz_add {c c' : ZC} {m : Nat} (h : zall LL c m = some c') (j : Nat) :
    evz c (m + j) = evz c' j := by
  unfold evz
  rw [zall_add, h]
  rfl

theorem cntz_add {c c' : ZC} {m : Nat} (h : zall LL c m = some c') :
    ∀ n, cntz c (m + n) = cntz c m + cntz c' n
  | 0 => rfl
  | n + 1 => by
    rw [← Nat.add_assoc, cntz_succ, cntz_add h n, cntz_succ, evz_add h, Nat.add_assoc]

/-- `c` runs to `c'` never in the boop state before `c'`, beeping `v` times. -/
def OR (c c' : ZC) (v : Nat) : Prop :=
  ∃ n, zall LL c n = some c' ∧ (∀ j, j < n → ∃ y, zall LL c j = some y ∧ y.q ≠ abcLogicB.beep) ∧
    cntz c n = v

theorem OR.trans {c c' c'' : ZC} {v w : Nat} (h1 : OR c c' v) (h2 : OR c' c'' w) : OR c c'' (v + w) := by
  obtain ⟨n, e1, f1, g1⟩ := h1
  obtain ⟨m, e2, f2, g2⟩ := h2
  refine ⟨n + m, by rw [zall_add, e1]; exact e2, fun j hj => ?_, by rw [cntz_add e1, g1, g2]⟩
  by_cases l : j < n
  · exact f1 j l
  · obtain ⟨y, hy, hq⟩ := f2 (j - n) (by omega)
    exact ⟨y, by rw [show j = n + (j - n) by omega, zall_add, e1]; exact hy, hq⟩

theorem OR.of_QR {c c' : ZC} (h : QR c c') : OR c c' 0 := by
  obtain ⟨n, e, f⟩ := h
  refine ⟨n, e, fun j hj => ?_, ?_⟩
  · obtain ⟨y, hy, -, hq⟩ := f j hj; exact ⟨y, hy, hq⟩
  · have : ∀ k, k ≤ n → cntz c k = 0 := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [cntz_succ, ih (by omega)]
        obtain ⟨y, hy, hq, -⟩ := f k (by omega)
        have : evz c k = false := by unfold evz; rw [hy]; simpa using hq
        rw [this]; rfl
    exact this n (Nat.le_refl _)

theorem OR.of_R2 {c c' : ZC} (h : R2 c c') : OR c c' 0 := OR.of_QR (QR.of_R2 h)

theorem QR.trans {c c' c'' : ZC} (h1 : QR c c') (h2 : QR c' c'') : QR c c'' := by
  obtain ⟨n, e1, f1⟩ := h1
  obtain ⟨m, e2, f2⟩ := h2
  refine ⟨n + m, by rw [zall_add, e1]; exact e2, fun j hj => ?_⟩
  by_cases l : j < n
  · exact f1 j l
  · obtain ⟨y, hy, hq⟩ := f2 (j - n) (by omega)
    exact ⟨y, by rw [show j = n + (j - n) by omega, zall_add, e1]; exact hy, hq⟩

theorem QR.refl (c : ZC) : QR c c := ⟨0, rfl, fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- One step to the right. -/
theorem zstep_R {q a w q' : Nat} (A R : List Nat) (h : LL.act q a = some (w, 1, q')) :
    LL.zstep (hdR q A (a :: R)) = some (hdR q' (A ++ [w]) R) := by
  rw [hdR_eq, hdR_eq]
  show (match LL.act q a with
    | none => none
    | some (w, r, q') => if r = 1 then some (⟨q', scons w (sapp A.reverse blank),
        stail (sapp (a :: R) blank)⟩ : ZC) else some (⟨q', stail (sapp A.reverse blank),
        scons (sapp A.reverse blank 0) (scons w (stail (sapp (a :: R) blank)))⟩ : ZC)) = _
  rw [h]
  simp only [ite_true, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append]
  rfl

/-- The beep step. -/
theorem OR.beep (A R : List Nat) :
    OR (hdR QABC.«BEEP» A (3 :: R)) (hdR QABC.«CG1» (A ++ [3]) R) 1 := by
  refine ⟨1, zstep_R (q := QABC.«BEEP») (a := 3) (w := 3) (q' := QABC.«CG1») A R (by decide),
    fun j hj => ?_, rfl⟩
  obtain rfl : j = 0 := by omega
  exact ⟨_, rfl, fun e => absurd e (by decide : QABC.«BEEP» ≠ abcLogicB.beep)⟩

/-- The boop step. -/
theorem boop_step (A R : List Nat) :
    LL.zstep (hdR QABC.«BOOP» A (2 :: R)) = some (hdR QABC.«CLN1» (A ++ [2]) R) :=
  zstep_R (q := QABC.«BOOP») (a := 2) (w := 2) (q' := QABC.«CLN1») A R (by decide)

/-! ## A round: start, copy, Euclid -/

/-- The round start: `E = M 1^a M 1^b M`, head on the last unit of `b`. -/
def lay (a b : Nat) : ZC := hd QABC.«A0» (1 :: O[a] ++ 1 :: O[b]) [1]

theorem start : R2 (hdR QABC.«I0» [] []) (lay 1 1) := init

theorem cpALoop (Y : List Nat) (hY : W13 Y) : ∀ k i j,
    R2 (hdR QABC.«CA» [] (1 :: Z[i] ++ O[k] ++ 1 :: Y ++ 1 :: O[j]))
      (hdR QABC.«CA» [] (1 :: Z[i + k] ++ 1 :: Y ++ 1 :: O[j + k]))
  | 0, i, j => by simpa using R2.refl _
  | k + 1, i, j => by
    have h1 := cpA Y i k j hY
    have h2 := cpALoop Y hY k (i + 1) (j + 1)
    rw [show i + 1 + k = i + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega] at h2
    cnorm
    exact h1.trans h2

theorem cpBLoop : ∀ k i m j n,
    R2 (hdR QABC.«CA» [] (1 :: Z[i] ++ 1 :: 2 :: Z[m] ++ O[k] ++ 1 :: O[j] ++ 1 :: 3 :: O[n]))
      (hdR QABC.«CA» [] (1 :: Z[i] ++ 1 :: 2 :: Z[m + k] ++ 1 :: O[j] ++ 1 :: 3 :: O[n + k]))
  | 0, i, m, j, n => by simpa using R2.refl _
  | k + 1, i, m, j, n => by
    have h1 := cpB i m k j n
    have h2 := cpBLoop k i (m + 1) j (n + 1)
    rw [show m + 1 + k = m + (k + 1) by omega, show n + 1 + k = n + (k + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- The composition copied: Euclid starts. -/
theorem copy (a b : Nat) :
    R2 (lay (a + 1) (b + 1))
      (hdR QABC.«EUu» (1 :: O[a + 1] ++ 1 :: O[b + 1] ++ [1]) (O[a + 1] ++ 1 :: O[b + 1] ++ [1])) := by
  have h0 := a0 (O[a + 1] ++ 1 :: O[b + 1]) (by simp)
  have h1 := cpALoop (O[b + 1]) (by simp) (a + 1) 0 0
  have h2 := cpB0 (a + 1) b (a + 1)
  have h3 := cpBLoop b (a + 1) 0 (a + 1) 0
  have h4 := cpEnd (a + 1) b
  unfold lay
  cnorm
  exact h0.trans (h1.trans (h2.trans (h3.trans h4)))

/-! ## Subtractive Euclid -/

theorem euLoop (X : List Nat) (hX : W0123 X) : ∀ k p m r q n s,
    R2 (hdR QABC.«EUu» (X ++ [1]) (B[p] ++ Z[m] ++ O[k + r] ++ 1 :: B[q] ++ Z[n] ++ O[k + s] ++ [1]))
      (hdR QABC.«EUu» (X ++ [1]) (B[p] ++ Z[m + k] ++ O[r] ++ 1 :: B[q] ++ Z[n + k] ++ O[s] ++ [1]))
  | 0, p, m, r, q, n, s => by simpa using R2.refl _
  | k + 1, p, m, r, q, n, s => by
    have h1 := euP X p m (k + r) q n (k + s) hX
    have h2 := euLoop X hX k p (m + 1) r q (n + 1) s
    rw [show m + 1 + k = m + (k + 1) by omega, show n + 1 + k = n + (k + 1) by omega] at h2
    rw [show k + 1 + r = (k + r) + 1 by omega, show k + 1 + s = (k + s) + 1 by omega]
    cnorm
    exact h1.trans h2

/-- Where Euclid ends: the work area erased, `NX0` if `gcd ≥ 2`, `XE0` if `gcd = 1`. -/
def euEnd (X : List Nat) (g w : Nat) : ZC :=
  hd (if g = 1 then QABC.«XE0» else QABC.«NX0») (X ++ 1 :: B[w]) [0]

theorem euclid (X : List Nat) (hX : W0123 X) : ∀ N U V p q, U + V ≤ N → 1 ≤ U → 1 ≤ V →
    R2 (hdR QABC.«EUu» (X ++ [1]) (B[p] ++ O[U] ++ 1 :: B[q] ++ O[V] ++ [1]))
      (euEnd X (Nat.gcd U V) (p + q + U + V + 1)) := by
  intro N
  induction N with
  | zero => intro U V p q h hU hV; omega
  | succ N ih =>
    intro U V p q hN hU hV
    rcases Nat.lt_trichotomy U V with l | l | l
    · -- `v := v - u`
      have h1 := euLoop X hX U p 0 0 q 0 (V - U)
      have h2 := euU X p U q U (V - U - 1) hX
      have h3 := ih U (V - U) p (q + U) (by omega) hU (by omega)
      rw [show U + (V - U) = V by omega] at h1
      rw [show p + (q + U) + U + (V - U) + 1 = p + q + U + V + 1 by omega,
        show Nat.gcd U (V - U) = Nat.gcd U V by
          rw [← Nat.gcd_sub_self_right (Nat.le_of_lt l)]] at h3
      rw [show V - U = (V - U - 1) + 1 by omega] at h1 h3
      cnorm
      exact h1.trans (h2.trans h3)
    · subst l
      have h1 := euLoop X hX U p 0 0 q 0 0
      rw [Nat.gcd_self]
      simp only [Nat.add_zero] at h1
      rcases Nat.lt_or_ge U 2 with l | l
      · obtain rfl : U = 1 := by omega
        unfold euEnd
        rw [ite_eq_left rfl]
        cases p with
        | zero =>
          have h2 := euOne X q hX
          cnorm
          exact h1.trans h2
        | succ p =>
          have h2 := euOne1 X p q hX
          cnorm
          exact h1.trans h2
      · obtain ⟨u, rfl⟩ : ∃ u, U = u + 2 := ⟨U - 2, by omega⟩
        have h2 : R2 _ (hd QABC.«NX0» (X ++ 1 :: B[p + q + (u + 2) + (u + 2) + 1]) [0]) :=
          (euMore X p u q (u + 2) hX).trans (R2.of_eq (hd_blk (by simp; omega) (by simp <;> omega)))
        unfold euEnd
        rw [ite_eq_right (by omega)]
        cnorm
        exact h1.trans h2
    · -- `u := u - v`
      have h1 := euLoop X hX V p 0 (U - V) q 0 0
      have h2 := euV X p V (U - V - 1) q V hX
      have h3 := ih (U - V) V (p + V) q (by omega) (by omega) hV
      rw [show V + (U - V) = U by omega] at h1
      rw [show p + V + q + (U - V) + V + 1 = p + q + U + V + 1 by omega,
        show Nat.gcd (U - V) V = Nat.gcd U V by
          rw [← Nat.gcd_sub_self_left (Nat.le_of_lt l)]] at h3
      rw [show U - V = (U - V - 1) + 1 by omega] at h1 h3
      cnorm
      exact h1.trans (h2.trans h3)

/-! ## The next composition -/

/-- The composition after `(a, b)`. -/
def nxt (a b : Nat) : Nat × Nat := if 2 ≤ b then (a + 1, b - 1) else (1, a + 1)

theorem finish (a b k : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    R2 (hd QABC.«N2» (1 :: O[a] ++ 1 :: O[b]) (1 :: B[k])) (lay (nxt a b).1 (nxt a b).2) := by
  rw [show (1 :: B[k] : List Nat) = [1] ++ B[k] from rfl, hd_B]
  unfold nxt lay
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  by_cases h : 2 ≤ b
  · obtain ⟨b, rfl⟩ : ∃ b', b = b' + 2 := ⟨b - 2, by omega⟩
    rw [ite_eq_left h]
    have := n2More [] a b (by simp)
    cnorm
    exact this
  · obtain rfl : b = 1 := by omega
    rw [ite_eq_right h]
    have := n2One a
    cnorm
    exact this

/-- A composition with `gcd(a, b) > 1`: nothing output. -/
theorem notCoprime (a b : Nat) (h : Nat.gcd (a + 1) (b + 1) ≠ 1) :
    R2 (lay (a + 1) (b + 1)) (lay (nxt (a + 1) (b + 1)).1 (nxt (a + 1) (b + 1)).2) := by
  have h1 := copy a b
  have h2 := euclid (1 :: O[a + 1] ++ 1 :: O[b + 1]) (by simp) (a + 1 + (b + 1)) (a + 1) (b + 1) 0 0
    (Nat.le_refl _) (by omega) (by omega)
  simp only [List.replicate_zero, List.nil_append] at h2
  unfold euEnd at h2
  rw [ite_eq_right h] at h2
  have h3 := nx0 (1 :: O[a + 1] ++ 1 :: O[b]) [0] (0 + 0 + (a + 1) + (b + 1) + 1) (by simp) (by simp)
  have h4 := finish (a + 1) (b + 1) (0 + 0 + (a + 1) + (b + 1) + 1 + 1) (by omega) (by omega)
  rw [show (1 :: B[0 + 0 + (a + 1) + (b + 1) + 1 + 1] : List Nat) =
    1 :: (B[0 + 0 + (a + 1) + (b + 1) + 1] ++ [0]) by simp [List.replicate_succ']] at h4
  cnorm
  exact h1.trans (h2.trans (h3.trans h4))

/-- A coprime composition: on to `c := a + b`. -/
theorem coprime (a b : Nat) (h : Nat.gcd (a + 1) (b + 1) = 1) :
    R2 (lay (a + 1) (b + 1)) (hdR QABC.«CC» [] (1 :: O[a + 1] ++ 1 :: O[b + 1] ++ [1])) := by
  have h1 := copy a b
  have h2 := euclid (1 :: O[a + 1] ++ 1 :: O[b + 1]) (by simp) (a + 1 + (b + 1)) (a + 1) (b + 1) 0 0
    (Nat.le_refl _) (by omega) (by omega)
  simp only [List.replicate_zero, List.nil_append] at h2
  unfold euEnd at h2
  rw [h, ite_eq_left rfl] at h2
  have h3 := xeBack (1 :: O[a + 1] ++ 1 :: O[b + 1]) (a + 1 + (b + 1)) (by simp)
  rw [show (1 :: O[a + 1] ++ 1 :: O[b + 1]) ++ 1 :: 0 :: B[a + 1 + (b + 1)] =
    (1 :: O[a + 1] ++ 1 :: O[b + 1] ++ [1]) ++ B[a + 1 + (b + 1) + 1] by simp [List.replicate_succ],
    hdR_B] at h3
  rw [show ([0] : List Nat) = [] ++ B[1] from rfl, hd_B,
    show 0 + 0 + (a + 1) + (b + 1) + 1 = a + 1 + (b + 1) + 1 by omega] at h2
  cnorm
  exact h1.trans (h2.trans h3)

/-! ## `c := a + b` and `x := a b c` -/

theorem ccALoop (Y : List Nat) (hY : W13 Y) : ∀ k i j,
    R2 (hdR QABC.«CC» [] (1 :: Z[i] ++ O[k] ++ 1 :: Y ++ 1 :: O[j]))
      (hdR QABC.«CC» [] (1 :: Z[i + k] ++ 1 :: Y ++ 1 :: O[j + k]))
  | 0, i, j => by simpa using R2.refl _
  | k + 1, i, j => by
    have h1 := ccA Y i k j hY
    have h2 := ccALoop Y hY k (i + 1) (j + 1)
    rw [show i + 1 + k = i + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega] at h2
    cnorm
    exact h1.trans h2

theorem ccBLoop : ∀ k i m j,
    R2 (hdR QABC.«CC» [] (1 :: Z[i] ++ 1 :: Z[m] ++ O[k] ++ 1 :: O[j]))
      (hdR QABC.«CC» [] (1 :: Z[i] ++ 1 :: Z[m + k] ++ 1 :: O[j + k]))
  | 0, i, m, j => by simpa using R2.refl _
  | k + 1, i, m, j => by
    have h1 := ccB i m k j
    have h2 := ccBLoop k i (m + 1) (j + 1)
    rw [show m + 1 + k = m + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega] at h2
    cnorm
    exact h1.trans h2

theorem sumC (a b : Nat) :
    R2 (hdR QABC.«CC» [] (1 :: O[a] ++ 1 :: O[b] ++ [1]))
      (hdR QABC.«XO0» [] (1 :: O[a] ++ 1 :: O[b] ++ 1 :: O[a + b] ++ [1])) := by
  have h1 := ccALoop (O[b]) (by simp) a 0 0
  have h2 := ccBLoop b a 0 a
  have h3 := ccEnd a b (a + b)
  cnorm
  exact h1.trans (h2.trans h3)

theorem xcLoop (Z : List Nat) (hZ : W0123 Z) : ∀ k i j,
    R2 (hdR QABC.«XIc» (Z ++ Z[i]) (O[k] ++ 1 :: O[j]))
      (hdR QABC.«XIc» (Z ++ Z[i + k]) (1 :: O[j + k]))
  | 0, i, j => by simpa using R2.refl _
  | k + 1, i, j => by
    have h1 := xIc Z i k j hZ
    have h2 := xcLoop Z hZ k (i + 1) (j + 1)
    rw [show i + 1 + k = i + (k + 1) by omega, show j + 1 + k = j + (k + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- A unit of `b`: `c` units appended to `x`. -/
theorem xbUnit (X : List Nat) (hX : W0123 X) (i k c j : Nat) :
    R2 (hdR QABC.«XMb» (X ++ [1]) (Z[i] ++ 3 :: O[k] ++ 1 :: O[c] ++ 1 :: O[j]))
      (hdR QABC.«XMb» (X ++ [1]) (Z[i] ++ 2 :: O[k] ++ 1 :: O[c] ++ 1 :: O[j + c])) := by
  have h1 := xMb X (O[c]) i k j hX (by simp)
  have h2 := xcLoop (X ++ 1 :: Z[i] ++ 2 :: O[k] ++ [1]) (by simp [hX]) c 0 j
  have h3 := xIcEnd X (Z[i] ++ 2 :: O[k]) c (j + c) hX
    (W23.app (w2_rep (by omega)) (W23.cons (by omega) (w2_rep (by omega))))
  cnorm
  exact h1.trans (h2.trans h3)

theorem xbLoop (X : List Nat) (hX : W0123 X) (c : Nat) : ∀ k i j,
    R2 (hdR QABC.«XMb» (X ++ [1]) (Z[i] ++ O[k] ++ 1 :: O[c] ++ 1 :: O[j]))
      (hdR QABC.«XMb» (X ++ [1]) (Z[i + k] ++ 1 :: O[c] ++ 1 :: O[j + k * c]))
  | 0, i, j => by simpa using R2.refl _
  | k + 1, i, j => by
    have h1 := xbUnit X hX i k c j
    have h2 := xbLoop X hX c k (i + 1) (j + c)
    rw [show i + 1 + k = i + (k + 1) by omega,
      show j + c + k * c = j + (k + 1) * c by rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm c]] at h2
    cnorm
    exact h1.trans h2

/-- A unit of `a`: `b c` units appended to `x`. -/
theorem xaUnit (i k b c j : Nat) :
    R2 (hdR QABC.«XOa» [1] (Z[i] ++ 3 :: O[k] ++ 1 :: O[b] ++ 1 :: O[c] ++ 1 :: O[j]))
      (hdR QABC.«XOa» [1] (Z[i] ++ 2 :: O[k] ++ 1 :: O[b] ++ 1 :: O[c] ++ 1 :: O[j + b * c])) := by
  have h1 := xOa (O[b] ++ 1 :: O[c] ++ 1 :: O[j]) i k (by simp)
  have h2 := xbLoop (1 :: Z[i] ++ 2 :: O[k]) (by simp) c b 0 j
  have h3 := xMbEnd (Z[i] ++ 2 :: O[k]) (O[c] ++ 1 :: O[j + b * c]) b
    (W23.app (w2_rep (by omega)) (W23.cons (by omega) (w2_rep (by omega)))) (by simp)
  cnorm
  exact h1.trans (h2.trans h3)

theorem xaLoop (b c : Nat) : ∀ k i j,
    R2 (hdR QABC.«XOa» [1] (Z[i] ++ O[k] ++ 1 :: O[b] ++ 1 :: O[c] ++ 1 :: O[j]))
      (hdR QABC.«XOa» [1] (Z[i + k] ++ 1 :: O[b] ++ 1 :: O[c] ++ 1 :: O[j + k * (b * c)]))
  | 0, i, j => by simpa using R2.refl _
  | k + 1, i, j => by
    have h1 := xaUnit i k b c j
    have h2 := xaLoop b c k (i + 1) (j + b * c)
    rw [show i + 1 + k = i + (k + 1) by omega, show j + b * c + k * (b * c) = j + (k + 1) * (b * c) by
      rw [Nat.succ_mul, Nat.add_assoc, Nat.add_comm (b * c)]] at h2
    cnorm
    exact h1.trans h2

/-- The work area before `x`: `E` then `c`. -/
def X0 (a b c : Nat) : List Nat := 1 :: O[a] ++ 1 :: O[b] ++ 1 :: O[c] ++ [1]

/-- A trial divisor block of length `d`, its hole at `h`. -/
def dblk (d h : Nat) : List Nat := O[h] ++ 2 :: O[d - 1 - h]

/-- `x := a b c`; `d = d' = 1`. -/
theorem prod (a b : Nat) :
    R2 (hdR QABC.«XO0» [] (1 :: O[a] ++ 1 :: O[b] ++ 1 :: O[a + b] ++ [1]))
      (hdR QABC.«INC1» (X0 a b (a + b) ++ O[a * (b * (a + b))] ++ [1]) ([] ++ dblk 1 0 ++ 1 :: dblk 1 0 ++ [1])) := by
  have h1 := xo0 (O[a] ++ 1 :: O[b] ++ 1 :: O[a + b] ++ [1]) (by simp)
  have h2 := xaLoop b (a + b) a 0 0
  have h3 := xEnd (O[b] ++ 1 :: O[a + b] ++ 1 :: O[0 + a * (b * (a + b))]) a (by simp)
  show R2 _ (hdR QABC.«INC1» (X0 a b (a + b) ++ O[a * (b * (a + b))] ++ [1]) (2 :: [1, 2, 1]))
  rw [← hd_snoc]
  unfold X0
  cnorm
  exact h1.trans (h2.trans h3)

/-! ## The radical: one pass of `x` against `d` -/

theorem dblk_def (d h : Nat) : dblk d h = O[h] ++ 2 :: O[d - 1 - h] := rfl

@[simp] theorem w0_dblk (d h : Nat) : W0123 (dblk d h) := by simp [dblk]

/-- Unit `k` (from 1) of `x` after a pass with divisor `d`: kept (`2`) iff `d ∣ k`, else
deleted (`0`). -/
def cell (d k : Nat) : Nat := if k % d = 0 then 2 else 0

/-- The units processed, last first. -/
def procR (d : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => cell d (n + 1) :: procR d n

theorem cell_02 (d k : Nat) : cell d k = 0 ∨ cell d k = 2 := by
  unfold cell; split <;> simp

theorem procR_02 (d : Nat) : ∀ n, ∀ a ∈ procR d n, a = 0 ∨ a = 2
  | 0 => by simp [procR]
  | n + 1 => by
    intro a ha
    simp only [procR, List.mem_cons] at ha
    rcases ha with rfl | ha
    · exact cell_02 d (n + 1)
    · exact procR_02 d n a ha

theorem w0_of_02 {w : List Nat} (h : ∀ a ∈ w, a = 0 ∨ a = 2) : W0123 w := by
  intro a ha
  rcases h a ha with rfl | rfl <;> simp [S0123]

@[simp] theorem procR_length (d : Nat) : ∀ n, (procR d n).length = n
  | 0 => rfl
  | n + 1 => by simp [procR, procR_length d n]

theorem proc_last (X : List Nat) (hX : W0123 X) (d n : Nat) :
    ∃ Xp w, X ++ 1 :: (procR d n).reverse = Xp ++ [w] ∧ W0123 Xp ∧ (w = 1 ∨ w = 0 ∨ w = 2) := by
  cases n with
  | zero => exact ⟨X, 1, rfl, hX, Or.inl rfl⟩
  | succ n =>
    refine ⟨X ++ 1 :: (procR d n).reverse, cell d (n + 1), by simp [procR], ?_, ?_⟩
    · simp [hX, w0_of_02 (fun a ha => procR_02 d n a (List.mem_reverse.1 ha))]
    · rcases cell_02 d (n + 1) with h | h <;> simp [h]

theorem step_mod (d n : Nat) (hd : 0 < d) :
    (n % d + 1 < d → (n + 1) % d = n % d + 1 ∧ (n + 1) / d = n / d) ∧
    (¬ n % d + 1 < d → (n + 1) % d = 0 ∧ (n + 1) / d = n / d + 1) := by
  have e := Nat.div_add_mod n d
  have hm := Nat.mod_lt n hd
  constructor
  · intro h
    have : n + 1 = d * (n / d) + (n % d + 1) := by omega
    rw [this, Nat.mul_add_mod, Nat.mul_add_div hd, Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]
    exact ⟨rfl, rfl⟩
  · intro h
    have : n + 1 = d * (n / d + 1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    rw [this, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hd]
    exact ⟨rfl, rfl⟩

theorem rd2 (V R : List Nat) (hV : W0123 V) (hR : W0123 R) (g : Nat) :
    R2 (hd QABC.«RD2» (V ++ 1 :: B[g] ++ [3]) R) (hd QABC.«RD4» V (1 :: B[g] ++ 3 :: R)) := by
  cases g with
  | zero => simpa using rdNoGap V R hV hR
  | succ g => have := rdGap V R g hV hR; cnorm; exact this

theorem rd4 (X R : List Nat) (hX : W0123 X) (hR : W0123 R) (w u : Nat) (hw : w = 1 ∨ w = 0 ∨ w = 2) :
    R2 (hd QABC.«RD4» (X ++ w :: 3 :: O[u]) R) (hdR QABC.«SF» (X ++ [w, 0]) (O[u] ++ R)) := by
  rcases hw with rfl | rfl | rfl
  · exact rdM X R u hX hR
  · exact rdB X R u hX hR
  · exact rdK X R u hX hR

theorem rk4 (X R : List Nat) (hX : W0123 X) (hR : W0123 R) (w u : Nat) (hw : w = 1 ∨ w = 0 ∨ w = 2) :
    R2 (hd QABC.«RK4» (X ++ w :: 3 :: O[u]) R) (hdR QABC.«SF» (X ++ [w, 2]) (O[u] ++ R)) := by
  rcases hw with rfl | rfl | rfl
  · exact rkM X R u hX hR
  · exact rkB X R u hX hR
  · exact rkK X R u hX hR

theorem sw (V R : List Nat) (hV : W0123 V) (hR : W0123 R) (g k : Nat) :
    R2 (hd QABC.«SW» (V ++ 1 :: B[g] ++ [3]) (O[k] ++ 1 :: R))
      (hdR QABC.«SDH» (V ++ 1 :: B[g] ++ 2 :: O[k] ++ [1]) R) := by
  cases g with
  | zero => simpa using swNoGap V R k hV hR
  | succ g => have := swGap V R g k hV hR; cnorm; exact this

theorem rk2 (V R : List Nat) (hV : W0123 V) (hR : W0123 R) (g k : Nat) :
    R2 (hd QABC.«RK2» (V ++ 1 :: B[g] ++ 2 :: O[k]) R) (hd QABC.«RK4» V (1 :: B[g] ++ 2 :: O[k] ++ R)) := by
  cases g with
  | zero => simpa using rkNoGap V R k hV hR
  | succ g => have := rkGap V R g k hV hR; cnorm; exact this

/-- The hole of `d'` advanced (a kept unit). -/
theorem sdh (Q R : List Nat) (hQ : W0123 Q) (hR : W0123 R) (e h : Nat) (hh : h < e + 2) :
    R2 (hdR QABC.«SDH» (Q ++ [1]) (dblk (e + 2) h ++ 1 :: R))
      (hd QABC.«RK2» Q (1 :: dblk (e + 2) ((h + 1) % (e + 2)) ++ 1 :: R)) := by
  rw [dblk_def, dblk_def]
  rcases Nat.lt_or_ge h (e + 1) with l | l
  · rw [Nat.mod_eq_of_lt (by omega)]
    cases h with
    | zero =>
      have := eAdv0 Q R e hQ hR
      rw [show e + 2 - 1 - 0 = e + 1 by omega, show e + 2 - 1 - (0 + 1) = e by omega]
      cnorm; exact this
    | succ h =>
      have := eAdvH Q R h (e - h - 1) hQ hR
      rw [show e + 2 - 1 - (h + 1) = (e - h - 1) + 1 by omega,
        show e + 2 - 1 - (h + 1 + 1) = e - h - 1 by omega]
      cnorm; exact this
  · obtain rfl : h = e + 1 := by omega
    rw [show e + 1 + 1 = e + 2 from rfl, Nat.mod_self]
    have := eWrapH Q R e hQ hR
    rw [show e + 2 - 1 - (e + 1) = 0 by omega, show e + 2 - 1 - 0 = e + 1 by omega]
    cnorm; exact this

/-- The hole of `d` advanced: the unit is deleted. -/
theorem sgDel (W R : List Nat) (hW : W0123 W) (hR : W0123 R) (g e h : Nat) (hh : h + 1 < e + 2) :
    R2 (hdR QABC.«SGp» W (B[g] ++ dblk (e + 2) h ++ 1 :: R))
      (hd QABC.«RD2» (W ++ B[g] ++ [3]) (O[h] ++ 2 :: O[e - h] ++ 1 :: R)) := by
  rw [dblk_def]
  cases h with
  | zero =>
    have := sgDel0 W R g e hW hR
    rw [show e + 2 - 1 - 0 = e + 1 by omega]
    cnorm; exact this
  | succ h =>
    have := sgDelH W R g h (e - h - 1) hW hR
    rw [show e + 2 - 1 - (h + 1) = (e - h - 1) + 1 by omega, show e - (h + 1) = e - h - 1 by omega]
    cnorm; exact this

/-- The hole of `d` wraps: the unit is kept. -/
theorem sgKeep (W R : List Nat) (hW : W0123 W) (hR : W0123 R) (g e : Nat) :
    R2 (hdR QABC.«SGp» W (B[g] ++ dblk (e + 2) (e + 1) ++ 1 :: R))
      (hd QABC.«SW» (W ++ B[g] ++ [3]) (O[e + 1] ++ 1 :: R)) := by
  rw [dblk_def, show e + 2 - 1 - (e + 1) = 0 by omega]
  have := sgKeepH W R g e hW hR
  cnorm; exact this

/-- One unit of `x` processed. -/
theorem unitStep (Xp : List Nat) (hX : W0123 Xp) (w : Nat) (hw : w = 1 ∨ w = 0 ∨ w = 2)
    (u g e h h' : Nat) (hh : h < e + 2) (hh' : h' < e + 2) :
    R2 (hdR QABC.«SF» (Xp ++ [w]) (3 :: O[u] ++ 1 :: B[g] ++ dblk (e + 2) h ++ 1 :: dblk (e + 2) h' ++ [1]))
      (if h + 1 < e + 2 then
        hdR QABC.«SF» (Xp ++ [w, 0]) (O[u] ++ 1 :: B[g] ++ dblk (e + 2) (h + 1) ++ 1 :: dblk (e + 2) h' ++ [1])
      else
        hdR QABC.«SF» (Xp ++ [w, 2]) (O[u] ++ 1 :: B[g] ++ dblk (e + 2) 0 ++ 1 ::
          dblk (e + 2) ((h' + 1) % (e + 2)) ++ [1])) := by
  have hw0 : w < 4 := by omega
  have h1 := sfGo (Xp ++ [w]) (B[g] ++ dblk (e + 2) h ++ 1 :: dblk (e + 2) h' ++ [1]) u
    (by simp [hX, hw0]) (by simp)
  split
  · rename_i l
    have h2 := sgDel (Xp ++ [w] ++ 3 :: O[u] ++ [1]) (dblk (e + 2) h' ++ [1]) (by simp [hX, hw0]) (by simp)
      g e h l
    have h3 := rd2 (Xp ++ w :: 3 :: O[u]) (O[h] ++ 2 :: O[e - h] ++ 1 :: dblk (e + 2) h' ++ [1])
      (by simp [hX, hw0]) (by simp) g
    have h4 := rk4 Xp (1 :: B[g] ++ 3 :: O[h] ++ 2 :: O[e - h] ++ 1 :: dblk (e + 2) h' ++ [1]) hX
      (by simp) w u hw
    have h4 := rd4 Xp (1 :: B[g] ++ 3 :: O[h] ++ 2 :: O[e - h] ++ 1 :: dblk (e + 2) h' ++ [1]) hX
      (by simp) w u hw
    rw [dblk_def (e + 2) (h + 1), show e + 2 - 1 - (h + 1) = e - h by omega]
    cnorm
    exact h1.trans (h2.trans (h3.trans h4))
  · rename_i l
    obtain rfl : h = e + 1 := by omega
    have h2 := sgKeep (Xp ++ [w] ++ 3 :: O[u] ++ [1]) (dblk (e + 2) h' ++ [1]) (by simp [hX, hw0]) (by simp)
      g e
    have h3 := sw (Xp ++ w :: 3 :: O[u]) (dblk (e + 2) h' ++ [1]) (by simp [hX, hw0]) (by simp) g (e + 1)
    have h4 := sdh (Xp ++ w :: 3 :: O[u] ++ 1 :: B[g] ++ 2 :: O[e + 1]) [] (by simp [hX, hw0]) (by simp) e h' hh'
    have h5 := rk2 (Xp ++ w :: 3 :: O[u]) (1 :: dblk (e + 2) ((h' + 1) % (e + 2)) ++ [1]) (by simp [hX, hw0])
      (by simp) g (e + 1)
    have h6 := rk4 Xp (1 :: B[g] ++ 2 :: O[e + 1] ++ 1 :: dblk (e + 2) ((h' + 1) % (e + 2)) ++ [1]) hX
      (by simp) w u hw
    rw [dblk_def (e + 2) 0, show e + 2 - 1 - 0 = e + 1 by omega]
    cnorm
    exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))

/-- The pass, `n` units in. -/
theorem passN (X : List Nat) (hX : W0123 X) (e g x : Nat) : ∀ n, n ≤ x →
    R2 (hdR QABC.«SF» (X ++ [1]) (O[x] ++ 1 :: B[g] ++ dblk (e + 2) 0 ++ 1 :: dblk (e + 2) 0 ++ [1]))
      (hdR QABC.«SF» (X ++ 1 :: (procR (e + 2) n).reverse) (O[x - n] ++ 1 :: B[g] ++
        dblk (e + 2) (n % (e + 2)) ++ 1 :: dblk (e + 2) (n / (e + 2) % (e + 2)) ++ [1]))
  | 0, _ => by simpa [procR] using R2.refl _
  | n + 1, hn => by
    have ih := passN X hX e g x n (by omega)
    obtain ⟨Xp, w, e1, hXp, hw⟩ := proc_last X hX (e + 2) n
    have hu := unitStep Xp hXp w hw (x - n - 1) g e (n % (e + 2)) (n / (e + 2) % (e + 2))
      (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
    rw [show (3 :: O[x - n - 1] : List Nat) = O[x - n] by
      rw [← List.replicate_succ]; congr 1; omega] at hu
    rw [e1] at ih
    have hrev : X ++ 1 :: (procR (e + 2) (n + 1)).reverse = Xp ++ [w] ++ [cell (e + 2) (n + 1)] := by
      simp only [procR, List.reverse_cons]
      rw [← e1]; simp
    obtain ⟨s1, s2⟩ := step_mod (e + 2) n (by omega)
    split at hu
    · rename_i l
      obtain ⟨m1, d1⟩ := s1 l
      have hc : cell (e + 2) (n + 1) = 0 := by unfold cell; rw [m1]; simp
      rw [hrev, hc, m1, d1, show x - (n + 1) = x - n - 1 by omega]
      simpa using ih.trans hu
    · rename_i l
      obtain ⟨m1, d1⟩ := s2 l
      have hc : cell (e + 2) (n + 1) = 2 := by unfold cell; rw [m1]; simp
      rw [hrev, hc, m1, d1, show x - (n + 1) = x - n - 1 by omega,
        show (n / (e + 2) + 1) % (e + 2) = (n / (e + 2) % (e + 2) + 1) % (e + 2) by
          rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < e + 2 by omega)]]
      simpa using ih.trans hu

/-! ## The radical: restoring or reducing `x` -/

theorem w0_of_03 {w : List Nat} (h : ∀ a ∈ w, a = 0 ∨ a = 3) : W0123 w := by
  intro a ha
  rcases h a ha with rfl | rfl <;> simp [S0123]

theorem fr1W (X R : List Nat) (hX : W0123 X) (hR : W0123 R) : ∀ v : List Nat, (∀ a ∈ v, a = 0 ∨ a = 2) →
    R2 (hd QABC.«FR1» (X ++ 1 :: v.reverse) R) (hd QABC.«FR1» (X ++ [1]) (O[v.length] ++ R))
  | [], _ => by simpa using R2.refl _
  | a :: v, hv => by
    have hv' : ∀ b ∈ v, b = 0 ∨ b = 2 := fun b hb => hv b (by simp [hb])
    have hw : W0123 (X ++ 1 :: v.reverse) := by
      simp [hX, w0_of_02 (fun b hb => hv' b (List.mem_reverse.1 hb))]
    have h1 : R2 (hd QABC.«FR1» ((X ++ 1 :: v.reverse) ++ [a]) R)
        (hd QABC.«FR1» (X ++ 1 :: v.reverse) (3 :: R)) := by
      rcases hv a (by simp) with rfl | rfl
      · exact fr1B _ R hw hR
      · exact fr1K _ R hw hR
    have h2 := fr1W X (3 :: R) hX (by simp [hR]) v hv'
    rw [show X ++ 1 :: (a :: v).reverse = (X ++ 1 :: v.reverse) ++ [a] by simp, List.length_cons]
    cnorm
    exact h1.trans h2

theorem fr0W (X R : List Nat) (hX : W0123 X) (hR : W0123 R) : ∀ v : List Nat, (∀ a ∈ v, a = 0 ∨ a = 2) →
    (2 ∈ v → R2 (hd QABC.«FR0» (X ++ 1 :: v.reverse) R) (hd QABC.«FR1» (X ++ [1]) (O[v.length] ++ R))) ∧
    (2 ∉ v → R2 (hd QABC.«FR0» (X ++ 1 :: v.reverse) R) (hd QABC.«FR0» (X ++ [1]) (O[v.length] ++ R)))
  | [], _ => ⟨fun h => by simp at h, fun _ => by simpa using R2.refl _⟩
  | a :: v, hv => by
    have hv' : ∀ b ∈ v, b = 0 ∨ b = 2 := fun b hb => hv b (by simp [hb])
    have hw : W0123 (X ++ 1 :: v.reverse) := by
      simp [hX, w0_of_02 (fun b hb => hv' b (List.mem_reverse.1 hb))]
    rw [show X ++ 1 :: (a :: v).reverse = (X ++ 1 :: v.reverse) ++ [a] by simp, List.length_cons]
    obtain ⟨ih1, ih2⟩ := fr0W X (3 :: R) hX (by simp [hR]) v hv'
    rcases hv a (by simp) with rfl | rfl
    · have h1 := fr0B _ R hw hR
      refine ⟨fun h => ?_, fun h => ?_⟩
      · have h2 := ih1 (by simpa using h)
        cnorm; exact h1.trans h2
      · have h2 := ih2 (fun h' => h (by simp [h']))
        cnorm; exact h1.trans h2
    · have h1 := fr0K _ R hw hR
      have h2 := fr1W X (3 :: R) hX (by simp [hR]) v hv'
      refine ⟨fun _ => ?_, fun h => absurd (by simp) h⟩
      cnorm; exact h1.trans h2

theorem mem_procR (d : Nat) (hd : 0 < d) : ∀ k, 2 ∈ procR d k ↔ d ≤ k
  | 0 => by simp [procR]; omega
  | k + 1 => by
    simp only [procR, List.mem_cons, mem_procR d hd k]
    unfold cell
    constructor
    · rintro (h | h)
      · split at h
        · rename_i hm
          rcases Nat.lt_or_ge (k + 1) d with l | l
          · rw [Nat.mod_eq_of_lt l] at hm; omega
          · exact l
        · cases h
      · omega
    · intro h
      rcases Nat.lt_or_ge k d with l | l
      · left; rw [show k + 1 = d by omega, Nat.mod_self]; rfl
      · right; exact l

theorem count_procR (d : Nat) (hd : 0 < d) : ∀ k, (procR d k).count 2 = k / d
  | 0 => by simp [procR]
  | k + 1 => by
    simp only [procR, List.count_cons, count_procR d hd k]
    obtain ⟨s1, s2⟩ := step_mod d k hd
    unfold cell
    by_cases l : k % d + 1 < d
    · obtain ⟨m, q⟩ := s1 l
      rw [q]; simp [m]
    · obtain ⟨m, q⟩ := s2 l
      rw [q]; simp [m]

/-- The kept units as units, the deleted as holes. -/
def kp (a : Nat) : Nat := if a = 2 then 3 else 0

theorem su4W (X R : List Nat) (hX : W0123 X) (hR : W0123 R) : ∀ v : List Nat, (∀ a ∈ v, a = 0 ∨ a = 2) →
    R2 (hd QABC.«SU4» (X ++ 1 :: v.reverse) R) (hd QABC.«SU4» (X ++ [1]) ((v.map kp).reverse ++ R))
  | [], _ => by simpa using R2.refl _
  | a :: v, hv => by
    have hv' : ∀ b ∈ v, b = 0 ∨ b = 2 := fun b hb => hv b (by simp [hb])
    have hw : W0123 (X ++ 1 :: v.reverse) := by
      simp [hX, w0_of_02 (fun b hb => hv' b (List.mem_reverse.1 hb))]
    rw [show X ++ 1 :: (a :: v).reverse = (X ++ 1 :: v.reverse) ++ [a] by simp]
    rcases hv a (by simp) with rfl | rfl
    · have h1 := su4B _ R hw hR
      have h2 := su4W X (0 :: R) hX (by simp [hR]) v hv'
      simpa [kp] using h1.trans h2
    · have h1 := su4K _ R hw hR
      have h2 := su4W X (3 :: R) hX (by simp [hR]) v hv'
      simpa [kp] using h1.trans h2

theorem su5W (Y R : List Nat) (hY : W0123 Y) (hR : W0123 R) : ∀ w : List Nat, (∀ a ∈ w, a = 0 ∨ a = 3) →
    R2 (hdR QABC.«SU5» Y (w ++ R)) (hdR QABC.«SU5» (Y ++ w) R)
  | [], _ => by simpa using R2.refl _
  | a :: w, hw => by
    have hw' : ∀ b ∈ w, b = 0 ∨ b = 3 := fun b hb => hw b (by simp [hb])
    have h1 : R2 (hdR QABC.«SU5» Y (a :: (w ++ R))) (hdR QABC.«SU5» (Y ++ [a]) (w ++ R)) := by
      rcases hw a (by simp) with rfl | rfl
      · exact su5B Y _ hY (by simp [hR, w0_of_03 hw'])
      · exact su5One Y _ hY (by simp [hR, w0_of_03 hw'])
    have h2 := su5W (Y ++ [a]) R (by simp [hY]; rcases hw a (by simp) with rfl | rfl <;> omega) hR w hw'
    simpa using h1.trans h2

theorem cp4W (Y R : List Nat) (hY : W0123 Y) (hR : W0123 R) : ∀ v : List Nat, (∀ a ∈ v, a = 0 ∨ a = 3) →
    R2 (hd QABC.«CP4» (Y ++ v.reverse) R) (hd QABC.«CP4» Y (v.reverse ++ R))
  | [], _ => by simpa using R2.refl _
  | a :: v, hv => by
    have hv' : ∀ b ∈ v, b = 0 ∨ b = 3 := fun b hb => hv b (by simp [hb])
    have hw : W0123 (Y ++ v.reverse) := by
      simp [hY, w0_of_03 (fun b hb => hv' b (List.mem_reverse.1 hb))]
    have h1 : R2 (hd QABC.«CP4» ((Y ++ v.reverse) ++ [a]) R) (hd QABC.«CP4» (Y ++ v.reverse) (a :: R)) := by
      rcases hv a (by simp) with rfl | rfl
      · exact cp4B _ R hw hR
      · exact cp4One _ R hw hR
    have h2 := cp4W Y (a :: R) hY (by simp [hR]; rcases hv a (by simp) with rfl | rfl <;> omega) v hv'
    simpa using h1.trans h2

theorem cp5O (Y R : List Nat) (hY : W0123 Y) (hR : W0123 R) : ∀ k,
    R2 (hdR QABC.«CP5» Y (O[k] ++ R)) (hdR QABC.«CP5» (Y ++ O[k]) R)
  | 0 => by simpa using R2.refl _
  | k + 1 => by
    have h1 := cp5One Y (O[k] ++ R) hY (by simp [hR])
    have h2 := cp5O (Y ++ [3]) R (by simp [hY]) hR k
    simp only [List.append_assoc, List.singleton_append] at h2
    rw [List.replicate_succ]
    simpa using h1.trans h2

theorem cp6W (Y R : List Nat) (hY : W0123 Y) (hR : W0123 R) : ∀ w : List Nat, (∀ a ∈ w, a = 0 ∨ a = 3) →
    R2 (hdR QABC.«CP6» Y (w ++ R)) (hdR QABC.«CP6» (Y ++ w) R)
  | [], _ => by simpa using R2.refl _
  | a :: w, hw => by
    have hw' : ∀ b ∈ w, b = 0 ∨ b = 3 := fun b hb => hw b (by simp [hb])
    have h1 : R2 (hdR QABC.«CP6» Y (a :: (w ++ R))) (hdR QABC.«CP6» (Y ++ [a]) (w ++ R)) := by
      rcases hw a (by simp) with rfl | rfl
      · exact cp6B Y _ hY (by simp [hR, w0_of_03 hw'])
      · exact cp6One Y _ hY (by simp [hR, w0_of_03 hw'])
    have h2 := cp6W (Y ++ [a]) R (by simp [hY]; rcases hw a (by simp) with rfl | rfl <;> omega) hR w hw'
    simpa using h1.trans h2

theorem split03 : ∀ w : List Nat, (∀ a ∈ w, a = 0 ∨ a = 3) →
    ∃ k rest, w = O[k] ++ rest ∧ (rest = [] ∨ ∃ r', rest = 0 :: r')
  | [], _ => ⟨0, [], rfl, Or.inl rfl⟩
  | a :: w, hw => by
    rcases hw a (by simp) with rfl | rfl
    · exact ⟨0, 0 :: w, rfl, Or.inr ⟨w, rfl⟩⟩
    · obtain ⟨k, rest, e, h⟩ := split03 w (fun b hb => hw b (by simp [hb]))
      exact ⟨k + 1, rest, by rw [e]; rfl, h⟩

/-- Compaction: the units of `x` closed up, the holes absorbed into the gap. -/
theorem compact (X R : List Nat) (hX : W0123 X) (hR : W0123 R) : ∀ n, ∀ w : List Nat, w.length ≤ n →
    (∀ a ∈ w, a = 0 ∨ a = 3) → 1 ≤ w.count 3 →
    ∃ m, R2 (hd QABC.«CP2» (X ++ 1 :: w) (1 :: R)) (hd QABC.«SFL» (X ++ 1 :: O[w.count 3]) (1 :: B[m] ++ R))
  | 0, w, hn, _, hc => by
    have : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp at hc
  | n + 1, w, hn, hw, hc => by
    rcases List.eq_nil_or_concat w with rfl | ⟨w', b, rfl⟩
    · simp at hc
    simp only [List.concat_eq_append] at hn hw hc ⊢
    have hw' : ∀ a ∈ w', a = 0 ∨ a = 3 := fun a ha => hw a (by simp [ha])
    have hX1 : W0123 (X ++ 1 :: w') := by simp [hX, w0_of_03 hw']
    simp only [List.length_append, List.length_cons, List.length_nil] at hn
    rcases hw b (by simp) with rfl | rfl
    · have h1 := cpAbs (X ++ 1 :: w') R hX1 hR
      have hc' : 1 ≤ w'.count 3 := by simpa [List.count_append] using hc
      obtain ⟨m, h2⟩ := compact X (0 :: R) hX (by simp [hR]) n w' (by omega) hw' hc'
      refine ⟨m + 1, ?_⟩
      rw [show List.count (3 : Nat) (w' ++ [0]) = List.count (3 : Nat) w' by simp [List.count_append]]
      cnorm
      exact h1.trans h2
    · have h1 := cpLast (X ++ 1 :: w') R hX1 hR
      have h2 := cp4W (X ++ [1]) (3 :: 1 :: R) (by simp [hX]) (by simp [hR]) w'.reverse
        (fun a ha => hw' a (List.mem_reverse.1 ha))
      simp only [List.reverse_reverse] at h2
      have h3 := cp4End X (w' ++ 3 :: 1 :: R) hX (by simp [hR, w0_of_03 hw'])
      obtain ⟨k, rest, rfl, hr⟩ := split03 w' hw'
      have hrest : ∀ a ∈ rest, a = 0 ∨ a = 3 := fun a ha => hw' a (List.mem_append_right _ ha)
      have h4 := cp5O (X ++ [1]) (rest ++ 3 :: 1 :: R) (by simp [hX])
        (by simp [hR, w0_of_03 hrest]) k
      rcases hr with rfl | ⟨r', rfl⟩
      · have h5 := cp5One (X ++ [1] ++ O[k]) (1 :: R) (by simp [hX]) (by simp [hR])
        have h6 := cp5Done (X ++ [1] ++ O[k] ++ [3]) R (by simp [hX]) hR
        refine ⟨0, ?_⟩
        rw [show List.count (3 : Nat) (O[k] ++ [] ++ [3]) = k + 1 by simp [List.count_append]]
        cnorm
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6))))
      · have hr' : ∀ a ∈ r', a = 0 ∨ a = 3 := fun a ha => hw' a (by simp [ha])
        have hY : W0123 (X ++ [1] ++ O[k] ++ [3]) := by simp [hX]
        have h5 := cp5Fill (X ++ [1] ++ O[k]) (r' ++ 3 :: 1 :: R) (by simp [hX])
          (by simp [hR, w0_of_03 hr'])
        have h6 := cp6W (X ++ [1] ++ O[k] ++ [3]) (3 :: 1 :: R) hY (by simp [hR]) r' hr'
        have h7 := cp6One (X ++ [1] ++ O[k] ++ [3] ++ r') (1 :: R) (by simp [hX, w0_of_03 hr']) (by simp [hR])
        have h8 := cp6End (X ++ [1] ++ O[k] ++ [3] ++ r') R (by simp [hX, w0_of_03 hr']) hR
        have h9 := cpAbs (X ++ [1] ++ O[k] ++ [3] ++ r') R (by simp [hX, w0_of_03 hr']) hR
        obtain ⟨m, h10⟩ := compact X (0 :: R) hX (by simp [hR]) n (O[k] ++ 3 :: r')
          (by simp at hn ⊢; omega)
          (by intro a ha; simp at ha; rcases ha with ⟨-, rfl⟩ | rfl | ha <;> first | omega | exact hr' a ha)
          (by simp [List.count_append]; omega)
        refine ⟨m + 1, ?_⟩
        rw [show List.count (3 : Nat) (O[k] ++ 0 :: r' ++ [3]) = List.count (3 : Nat) (O[k] ++ 3 :: r') by
          simp [List.count_append]]
        cnorm
        exact h1.trans (h2.trans (h3.trans (h4.trans (h5.trans (h6.trans (h7.trans (h8.trans
          (h9.trans h10))))))))

theorem w0_rev {v : List Nat} (h : W0123 v) : W0123 v.reverse := fun b hb => h b (List.mem_reverse.1 hb)

end ZP.AB
