module

public import ZP.Cryptid.ABCSeg
public import ZP.Cryptid.Singmaster
public import ZP.Cryptid.ABCMath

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

/-- `a`, `b` copied, before Euclid. -/
def cpd (a b : Nat) : ZC :=
  hdR QABC.«EUu» (1 :: O[a + 1] ++ 1 :: O[b + 1] ++ [1]) (O[a + 1] ++ 1 :: O[b + 1] ++ [1])

/-- A composition with `gcd(a, b) > 1`: nothing output. -/
theorem notCoprime (a b : Nat) (h : Nat.gcd (a + 1) (b + 1) ≠ 1) :
    R2 (cpd a b) (lay (nxt (a + 1) (b + 1)).1 (nxt (a + 1) (b + 1)).2) := by
  have h2 := euclid (1 :: O[a + 1] ++ 1 :: O[b + 1]) (by simp) (a + 1 + (b + 1)) (a + 1) (b + 1) 0 0
    (Nat.le_refl _) (by omega) (by omega)
  simp only [List.replicate_zero, List.nil_append] at h2
  unfold euEnd at h2
  rw [ite_eq_right h] at h2
  have h3 := nx0 (1 :: O[a + 1] ++ 1 :: O[b]) [0] (0 + 0 + (a + 1) + (b + 1) + 1) (by simp) (by simp)
  have h4 := finish (a + 1) (b + 1) (0 + 0 + (a + 1) + (b + 1) + 1 + 1) (by omega) (by omega)
  rw [show (1 :: B[0 + 0 + (a + 1) + (b + 1) + 1 + 1] : List Nat) =
    1 :: (B[0 + 0 + (a + 1) + (b + 1) + 1] ++ [0]) by simp [List.replicate_succ']] at h4
  unfold cpd
  cnorm
  exact h2.trans (h3.trans h4)

/-- A coprime composition: on to `c := a + b`. -/
theorem coprime (a b : Nat) (h : Nat.gcd (a + 1) (b + 1) = 1) :
    R2 (cpd a b) (hdR QABC.«CC» [] (1 :: O[a + 1] ++ 1 :: O[b + 1] ++ [1])) := by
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
  unfold cpd
  cnorm
  exact h2.trans h3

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

@[simp] theorem w23_nil : W23 [] := fun _ h => by simp at h

@[simp] theorem w23_app {u v : List Nat} : W23 (u ++ v) ↔ W23 u ∧ W23 v :=
  ⟨fun h => ⟨fun a ha => h a (by simp [ha]), fun a ha => h a (by simp [ha])⟩,
   fun ⟨h1, h2⟩ a ha => (List.mem_append.1 ha).elim (h1 a) (h2 a)⟩

@[simp] theorem w23_cons {a : Nat} {u : List Nat} : W23 (a :: u) ↔ (a = 2 ∨ a = 3) ∧ W23 u :=
  ⟨fun h => ⟨by simpa [S23] using h a (by simp), fun b hb => h b (by simp [hb])⟩,
   fun ⟨h1, h2⟩ b hb => by
     rcases List.mem_cons.1 hb with rfl | hb
     · rcases h1 with rfl | rfl <;> simp [S23]
     · exact h2 b hb⟩

theorem w0_of_23 {w : List Nat} (h : W23 w) : W0123 w := fun a ha => by
  have := h a ha; simp [S23] at this; rcases this with rfl | rfl <;> simp [S0123]

@[simp] theorem w23_O (k : Nat) : W23 O[k] := fun a ha => by
  rw [List.eq_of_mem_replicate ha]; simp [S23]

theorem kp_count : ∀ v : List Nat, (∀ a ∈ v, a = 0 ∨ a = 2) → (v.map kp).count 3 = v.count 2
  | [], _ => rfl
  | a :: v, hv => by
    have ih := kp_count v (fun b hb => hv b (by simp [hb]))
    rcases hv a (by simp) with rfl | rfl <;> simp [kp, ih]

theorem kp_03 (v : List Nat) : ∀ a ∈ (v.map kp).reverse, a = 0 ∨ a = 3 := by
  intro a ha
  simp only [List.mem_reverse, List.mem_map] at ha
  obtain ⟨b, -, rfl⟩ := ha
  unfold kp; split <;> simp

/-! ## The radical: the end of a pass -/

/-- At the start of a pass: `x`, the gap `g`, the divisor blocks of length `d`. -/
def ps (X : List Nat) (x g d : Nat) : ZC :=
  hdR QABC.«SF» (X ++ [1]) (O[x] ++ 1 :: B[g] ++ dblk d 0 ++ 1 :: dblk d 0 ++ [1])

theorem su2Any (V R : List Nat) (hV : W0123 V) (hR : W0123 R) (g : Nat) :
    R2 (hd QABC.«SU2» (V ++ 1 :: B[g] ++ [2]) R) (hd QABC.«SU4» V (1 :: B[g] ++ 2 :: R)) := by
  cases g with
  | zero => simpa using su2NoGap V R hV hR
  | succ g => have h := su2Gap V R g hV hR; cnorm; exact h

theorem fd2Any (V R : List Nat) (hV : W0123 V) (hR : W0123 R) (g : Nat) :
    R2 (hd QABC.«FD2» (V ++ 1 :: B[g] ++ [2]) R) (hd QABC.«FR0» V (1 :: B[g] ++ 2 :: R)) := by
  cases g with
  | zero => simpa using fd2NoGap V R hV hR
  | succ g => have h := fd2Gap V R g hV hR; cnorm; exact h

theorem seNAny (V R : List Nat) (hV : W0123 V) (hR : W0123 R) (g : Nat) :
    R2 (hdR QABC.«SF» V (1 :: B[g] ++ 3 :: R)) (hd QABC.«FR0» V (1 :: B[g] ++ 3 :: R)) := by
  cases g with
  | zero => simpa using seNNoGap V R hV hR
  | succ g => have h := seNGap V R g hV hR; cnorm; exact h

theorem ibAny (V R : List Nat) (hV : W0123 V) (hR : W0123 R) (g k m : Nat) :
    R2 (hd QABC.«IB1» (V ++ 1 :: B[g] ++ 2 :: O[k] ++ 1 :: 2 :: O[m]) (1 :: R))
      (hd QABC.«SFL» V (1 :: B[g] ++ 2 :: O[k] ++ 1 :: 2 :: O[m] ++ 1 :: R)) := by
  cases g with
  | zero => simpa using ibNoGap V R k m hV hR
  | succ g => have h := ibGap V R g k m hV hR; cnorm; exact h

theorem dblk_cons (d h : Nat) (hh : h < d) :
    ∃ y P, dblk d h = y :: P ∧ (y = 2 ∨ y = 3) ∧ W23 P ∧ P.length = d - 1 ∧ (h = 0 → y = 2) := by
  cases h with
  | zero => exact ⟨2, O[d - 1], by simp [dblk], by simp, by simp, by simp, fun _ => rfl⟩
  | succ h => exact ⟨3, O[h] ++ 2 :: O[d - 1 - (h + 1)], by simp [dblk, List.replicate_succ], by simp,
      by simp, by simp; omega, fun e => by omega⟩

theorem incStep (W P R : List Nat) (hW : W0123 W) (hP : W23 P) (hR : W0123 R) (g y z : Nat)
    (hy : y = 2 ∨ y = 3) (hz : z = 2 ∨ z = 3) :
    R2 (hdR QABC.«INC1» W (B[g] ++ y :: P ++ 1 :: z :: R))
      (hdR QABC.«IN4» (W ++ B[g] ++ 2 :: O[P.length] ++ [3, 1]) R) := by
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · simpa using inc00 W P R g hW hP hR
  · simpa using inc01 W P R g hW hP hR
  · simpa using inc10 W P R g hW hP hR
  · simpa using inc11 W P R g hW hP hR

theorem in4Any (W Q : List Nat) (hW : W0123 W) (hQ : W23 Q) (z : Nat) (_hz : z = 2 ∨ z = 3) :
    R2 (hdR QABC.«IN4» W (Q ++ [1])) (hd QABC.«IB1» (W ++ 2 :: O[Q.length + 1]) [1]) := by
  cases Q with
  | nil => simpa using in4One W hW
  | cons y Q =>
    simp only [w23_cons] at hQ
    rcases hQ.1 with rfl | rfl
    · have h := in40 W Q hW hQ.2; simp only [List.length_cons]; cnorm; exact h
    · have h := in41 W Q hW hQ.2; simp only [List.length_cons]; cnorm; exact h

/-- `d := d + 1`, both holes back at 0. -/
theorem incW (X : List Nat) (hX : W0123 X) (x g d h h' : Nat) (hx : 1 ≤ x) (hd : 1 ≤ d)
    (hh : h < d) (hh' : h' < d) :
    R2 (hdR QABC.«INC1» (X ++ 1 :: O[x] ++ [1]) (B[g] ++ dblk d h ++ 1 :: dblk d h' ++ [1]))
      (ps X x g (d + 1)) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  obtain ⟨y, P, e1, hy, hP, lP, -⟩ := dblk_cons (e + 1) h hh
  obtain ⟨z, Q, e2, hz, hQ, lQ, -⟩ := dblk_cons (e + 1) h' hh'
  have h1 := incStep (X ++ 1 :: O[x] ++ [1]) P (Q ++ [1]) (by simp [hX]) hP (by simp [w0_of_23 hQ]) g y z hy hz
  have h2 := in4Any (X ++ 1 :: O[x] ++ [1] ++ B[g] ++ 2 :: O[P.length] ++ [3, 1]) Q (by simp [hX]) hQ z hz
  have h3 := ibAny (X ++ 1 :: O[x]) [] (by simp [hX]) (by simp) g (e + 1) (e + 1)
  obtain ⟨u, rfl⟩ : ∃ u, x = u + 1 := ⟨x - 1, by omega⟩
  have h4 := sfl X (1 :: B[g] ++ 2 :: O[e + 1] ++ 1 :: 2 :: O[e + 1] ++ [1]) u hX (by simp)
  rw [lP, lQ, Nat.add_sub_cancel] at *
  rw [e1, e2]
  unfold ps dblk
  simp only [Nat.sub_zero, Nat.add_sub_cancel, List.replicate_zero, List.nil_append] at *
  cnorm
  exact h1.trans (h2.trans (h3.trans h4))

theorem dblk_zero (e : Nat) : dblk (e + 2) 0 = 2 :: O[e + 1] := by simp [dblk]

theorem dblk_pos (d h : Nat) (hh : 0 < h) : dblk d h = 3 :: (O[h - 1] ++ 2 :: O[d - 1 - h]) := by
  obtain ⟨h, rfl⟩ : ∃ k, h = k + 1 := ⟨h - 1, by omega⟩
  simp [dblk, List.replicate_succ]

theorem pass_end (X : List Nat) (hX : W0123 X) (e g x : Nat) :
    R2 (ps X x g (e + 2)) (hdR QABC.«SF» (X ++ 1 :: (procR (e + 2) x).reverse) (1 :: B[g] ++
      dblk (e + 2) (x % (e + 2)) ++ 1 :: dblk (e + 2) (x / (e + 2) % (e + 2)) ++ [1])) := by
  simpa [ps] using passN X hX e g x x (Nat.le_refl _)

theorem w0_procR (X : List Nat) (hX : W0123 X) (d x : Nat) : W0123 (X ++ 1 :: (procR d x).reverse) := by
  simp [hX, w0_of_02 (fun b hb => procR_02 d x b (List.mem_reverse.1 hb))]

/-- `d² | x`: `x := x / d`. -/
theorem passSq (X : List Nat) (hX : W0123 X) (e g x : Nat) (hx : 1 ≤ x)
    (h1 : x % (e + 2) = 0) (h2 : x / (e + 2) % (e + 2) = 0) :
    ∃ g', R2 (ps X x g (e + 2)) (ps X (x / (e + 2)) g' (e + 2)) := by
  have s0 := pass_end X hX e g x
  rw [h1, h2, dblk_zero] at s0
  have hV := w0_procR X hX (e + 2) x
  have hP := procR_02 (e + 2) x
  have s1 := seSq (X ++ 1 :: (procR (e + 2) x).reverse) g (e + 1) (e + 1) hV
  have s2 := su2Any _ (O[e + 1] ++ 1 :: 2 :: O[e + 1] ++ [1]) hV (by simp) g
  have hR0 : W0123 (B[g] ++ 2 :: O[e + 1] ++ 1 :: 2 :: O[e + 1] ++ [1]) := by simp
  have s3 := su4W X (1 :: (B[g] ++ 2 :: O[e + 1] ++ 1 :: 2 :: O[e + 1] ++ [1])) hX (by simp) _ hP
  have hw := kp_03 (procR (e + 2) x)
  have s4 := su4End X (((procR (e + 2) x).map kp).reverse ++ 1 :: (B[g] ++ 2 :: O[e + 1] ++ 1 :: 2 :: O[e + 1] ++ [1]))
    hX (by simp [w0_of_03 hw])
  have s5 := su5W (X ++ [1]) (1 :: (B[g] ++ 2 :: O[e + 1] ++ 1 :: 2 :: O[e + 1] ++ [1])) (by simp [hX])
    (by simp) _ hw
  have s6 := su5End (X ++ [1] ++ ((procR (e + 2) x).map kp).reverse) (B[g] ++ 2 :: O[e + 1] ++ 1 :: 2 :: O[e + 1] ++ [1])
    (by simp [hX, w0_of_03 hw]) hR0
  have hc : (((procR (e + 2) x).map kp).reverse).count 3 = x / (e + 2) := by
    rw [List.count_reverse, kp_count _ hP, count_procR _ (by omega)]
  have hle : e + 2 ≤ x := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h1)
  have hq : 1 ≤ x / (e + 2) := Nat.div_pos hle (by omega)
  obtain ⟨m, s7⟩ := compact X _ hX hR0 _ _ (Nat.le_refl _) hw (by rw [hc]; exact hq)
  rw [hc] at s7
  obtain ⟨u, hu⟩ : ∃ u, x / (e + 2) = u + 1 := ⟨x / (e + 2) - 1, by omega⟩
  rw [hu] at s7 ⊢
  have s8 := sfl X (1 :: B[m] ++ (B[g] ++ 2 :: O[e + 1] ++ 1 :: 2 :: O[e + 1] ++ [1])) u hX (by simp)
  refine ⟨m + g, ?_⟩
  unfold ps at s0 ⊢; simp only [dblk_zero] at s0 ⊢
  cnorm
  exact s0.trans (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8)))))))

/-- Not `d² | x`: `x` restored (the `FR0` sweep). -/
theorem passFR (X : List Nat) (hX : W0123 X) (e g x : Nat)
    (hn : ¬ (x % (e + 2) = 0 ∧ x / (e + 2) % (e + 2) = 0)) :
    R2 (ps X x g (e + 2)) (hd QABC.«FR0» (X ++ 1 :: (procR (e + 2) x).reverse) (1 :: B[g] ++
      dblk (e + 2) (x % (e + 2)) ++ 1 :: dblk (e + 2) (x / (e + 2) % (e + 2)) ++ [1])) := by
  have s0 := pass_end X hX e g x
  have hV := w0_procR X hX (e + 2) x
  by_cases h1 : x % (e + 2) = 0
  · have h2 : 0 < x / (e + 2) % (e + 2) := by omega
    rw [h1, dblk_zero, dblk_pos _ _ h2] at s0 ⊢
    have s1 := seNq (X ++ 1 :: (procR (e + 2) x).reverse) g (e + 1) (x / (e + 2) % (e + 2) - 1)
      (e + 2 - 1 - x / (e + 2) % (e + 2)) hV
    have s2 := fd2Any _ (O[e + 1] ++ 1 :: 3 :: (O[x / (e + 2) % (e + 2) - 1] ++ 2 ::
      O[e + 2 - 1 - x / (e + 2) % (e + 2)]) ++ [1]) hV (by simp) g
    cnorm
    exact s0.trans (s1.trans s2)
  · rw [dblk_pos _ _ (by omega : 0 < x % (e + 2))] at s0 ⊢
    have s1 := seNAny (X ++ 1 :: (procR (e + 2) x).reverse) ((O[x % (e + 2) - 1] ++ 2 ::
      O[e + 2 - 1 - x % (e + 2)]) ++ 1 :: dblk (e + 2) (x / (e + 2) % (e + 2)) ++ [1]) hV (by simp) g
    cnorm
    exact s0.trans s1

/-- Not `d² | x`, `d ≤ x`: `d := d + 1`. -/
theorem passNx (X : List Nat) (hX : W0123 X) (e g x : Nat) (hle : e + 2 ≤ x)
    (hn : ¬ (x % (e + 2) = 0 ∧ x / (e + 2) % (e + 2) = 0)) :
    R2 (ps X x g (e + 2)) (ps X x g (e + 3)) := by
  have s1 := passFR X hX e g x hn
  have s2 := (fr0W X (1 :: B[g] ++ dblk (e + 2) (x % (e + 2)) ++ 1 :: dblk (e + 2) (x / (e + 2) % (e + 2)) ++ [1])
    hX (by simp) _ (procR_02 (e + 2) x)).1 ((mem_procR _ (by omega) x).2 hle)
  obtain ⟨u, rfl⟩ : ∃ u, x = u + 1 := ⟨x - 1, by omega⟩
  have s3 := fr1M X (B[g] ++ dblk (e + 2) ((u + 1) % (e + 2)) ++ 1 :: dblk (e + 2) ((u + 1) / (e + 2) % (e + 2)) ++ [1])
    u hX (by simp)
  have s4 := incW X hX (u + 1) g (e + 2) ((u + 1) % (e + 2)) ((u + 1) / (e + 2) % (e + 2)) (by omega) (by omega)
    (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  simp only [procR_length] at s2
  cnorm
  exact s1.trans (s2.trans (s3.trans s4))

/-- `x < d`: the radical done, `x` restored. -/
theorem passDone (X : List Nat) (hX : W0123 X) (e g x : Nat) (hx : 1 ≤ x) (hlt : x < e + 2) :
    R2 (ps X x g (e + 2)) (hdR QABC.«TM1» (X ++ [1]) (O[x] ++ 1 :: B[g] ++ dblk (e + 2) x ++ 1 ::
      dblk (e + 2) 0 ++ [1])) := by
  have hm : x % (e + 2) = x := Nat.mod_eq_of_lt hlt
  have hd : x / (e + 2) = 0 := Nat.div_eq_of_lt hlt
  have s1 := passFR X hX e g x (by omega)
  have s2 := (fr0W X (1 :: B[g] ++ dblk (e + 2) (x % (e + 2)) ++ 1 :: dblk (e + 2) (x / (e + 2) % (e + 2)) ++ [1])
    hX (by simp) _ (procR_02 (e + 2) x)).2 (fun h => by have := (mem_procR _ (by omega) x).1 h; omega)
  have s3 := fr0M X (O[x] ++ 1 :: B[g] ++ dblk (e + 2) (x % (e + 2)) ++ 1 :: dblk (e + 2) (x / (e + 2) % (e + 2)) ++ [1])
    hX (by simp)
  rw [hm, hd, Nat.zero_mod] at s1 s2 s3
  simp only [procR_length] at s2
  cnorm
  exact s1.trans (s2.trans s3)

/-- The radical done: `r` left, the blocks of length `d`. -/
def tm1 (X : List Nat) (r g d : Nat) : ZC :=
  hdR QABC.«TM1» (X ++ [1]) (O[r] ++ 1 :: B[g] ++ dblk d r ++ 1 :: dblk d 0 ++ [1])

/-- The radical loop: from `x` and `d = e + 2` (no `m² | x` for `2 ≤ m < d`) to `r = rad x`. -/
theorem radLoop (X : List Nat) (hX : W0123 X) : ∀ x, 1 ≤ x → ∀ k e g, x + 1 - (e + 2) ≤ k →
    (∀ m, 2 ≤ m → m < e + 2 → ¬ m * m ∣ x) →
    ∃ r d g', PD x r ∧ SqF r ∧ 1 ≤ r ∧ r < d ∧ 2 ≤ d ∧ R2 (ps X x g (e + 2)) (tm1 X r g' d) := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ihx =>
    intro hx k
    have done : ∀ e g, x < e + 2 → (∀ m, 2 ≤ m → m < e + 2 → ¬ m * m ∣ x) →
        ∃ r d g', PD x r ∧ SqF r ∧ 1 ≤ r ∧ r < d ∧ 2 ≤ d ∧ R2 (ps X x g (e + 2)) (tm1 X r g' d) :=
      fun e g hlt hinv => ⟨x, e + 2, g, pd_refl x, fun m hm hd => hinv m hm
        (by have := Nat.le_of_dvd (by omega) hd; have := Nat.le_mul_self m; omega) hd,
        hx, hlt, by omega, passDone X hX e g x hx hlt⟩
    induction k with
    | zero => intro e g hk hinv; exact done e g (by omega) hinv
    | succ k ihk =>
      intro e g hk hinv
      by_cases hlt : x < e + 2
      · exact done e g hlt hinv
      by_cases hs : x % (e + 2) = 0 ∧ x / (e + 2) % (e + 2) = 0
      · obtain ⟨g', h1⟩ := passSq X hX e g x hx hs.1 hs.2
        have hdv := (sq_iff x (e + 2) (by omega)).2 hs
        have hq : 1 ≤ x / (e + 2) := Nat.div_pos (by omega) (by omega)
        have hlt' : x / (e + 2) < x := Nat.div_lt_self (by omega) (by omega)
        have hxd : x / (e + 2) ∣ x := Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hs.1)
        obtain ⟨r, d, g'', p1, p2, p3, p4, p5, h2⟩ := ihx _ hlt' hq (x / (e + 2) + 1) e g' (by omega)
          (fun m hm hm' hd => hinv m hm hm' (Nat.dvd_trans hd hxd))
        exact ⟨r, d, g'', pd_trans (pd_div x (e + 2) (by omega) hdv) p1, p2, p3, p4, p5, h1.trans h2⟩
      · have h1 := passNx X hX e g x (by omega) hs
        obtain ⟨r, d, g', p1, p2, p3, p4, p5, h2⟩ := ihk (e + 1) g (by omega) (fun m hm hm' hd => by
          rcases Nat.lt_or_ge m (e + 2) with l | l
          · exact hinv m hm l hd
          · obtain rfl : m = e + 2 := by omega
            exact hs ((sq_iff x _ (by omega)).1 hd))
        exact ⟨r, d, g', p1, p2, p3, p4, p5, h1.trans h2⟩

/-! ## `d`, `d'` erased to `L = R = 1`; `c` against `r` -/

theorem w23_snoc (Q : List Nat) (hQ : W23 Q) (hne : Q ≠ []) :
    ∃ P z, Q = P ++ [z] ∧ (z = 2 ∨ z = 3) ∧ W23 P := by
  rcases List.eq_nil_or_concat Q with h | ⟨P, z, rfl⟩
  · exact absurd h hne
  · rw [List.concat_eq_append] at hQ ⊢
    have := w23_app.1 hQ; exact ⟨P, z, rfl, by simpa using this.2, this.1⟩

theorem dblk_snoc (e h : Nat) (hh : h < e + 2) :
    ∃ y P z, dblk (e + 2) h = y :: (P ++ [z]) ∧ (y = 2 ∨ y = 3) ∧ (z = 2 ∨ z = 3) ∧ W23 P ∧
      P.length = e := by
  obtain ⟨y, Q, e1, hy, hQ, lQ, -⟩ := dblk_cons (e + 2) h hh
  obtain ⟨P, z, rfl, hz, hP⟩ := w23_snoc Q hQ (by rintro rfl; simp at lQ)
  exact ⟨y, P, z, e1, hy, hz, hP, by simp at lQ; omega⟩

theorem tmDAny (X P R : List Nat) (hX : W0123 X) (hP : W23 P) (hR : W0123 R) (r g y z : Nat)
    (hy : y = 2 ∨ y = 3) (hz : z = 2 ∨ z = 3) :
    R2 (hdR QABC.«TM1» (X ++ [1]) (O[r] ++ 1 :: B[g] ++ y :: (P ++ z :: 1 :: R)))
      (hdR QABC.«TM5» (X ++ 1 :: O[r] ++ 1 :: B[g] ++ 0 :: B[P.length] ++ [3]) (1 :: R)) := by
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · simpa using tmD00 X P R r g hX hP hR
  · simpa using tmD01 X P R r g hX hP hR
  · simpa using tmD10 X P R r g hX hP hR
  · simpa using tmD11 X P R r g hX hP hR

theorem tmEAny (X P : List Nat) (hX : W0123 X) (hP : W23 P) (r g y z : Nat)
    (hy : y = 2 ∨ y = 3) (hz : z = 2 ∨ z = 3) :
    R2 (hdR QABC.«TM5» (X ++ 1 :: O[r] ++ 1 :: 0 :: B[g] ++ [3]) (1 :: y :: (P ++ [z, 1])))
      (hd QABC.«PR» (X ++ 1 :: O[r]) (1 :: 0 :: B[g] ++ 3 :: 1 :: 0 :: B[P.length] ++ [3, 1])) := by
  rcases hy with rfl | rfl <;> rcases hz with rfl | rfl
  · simpa using tmE00 X P r g hX hP
  · simpa using tmE01 X P r g hX hP
  · simpa using tmE10 X P r g hX hP
  · simpa using tmE11 X P r g hX hP

/-- The blocks of `d` and `d'` erased: `L = R = 1`. -/
theorem tmW (X : List Nat) (hX : W0123 X) (r g e : Nat) (hrd : r < e + 2) :
    R2 (tm1 X r g (e + 2)) (hd QABC.«PR» (X ++ 1 :: O[r]) (1 :: B[g + e + 1] ++ 3 :: 1 :: B[e + 1] ++ [3, 1])) := by
  obtain ⟨y, P, z, e1, hy, hz, hP, lP⟩ := dblk_snoc e r hrd
  obtain ⟨y', P', z', e2, hy', hz', hP', lP'⟩ := dblk_snoc e 0 (by omega)
  have h1 := tmDAny X P (dblk (e + 2) 0 ++ [1]) hX hP (by simp) r g y z hy hz
  have h2 := tmEAny X P' hX hP' r (g + P.length) y' z' hy' hz'
  unfold tm1
  rw [e1, e2] at *
  rw [lP] at h1 h2; rw [lP'] at h2
  cnorm
  exact h1.trans h2

theorem prLoop (Y R : List Nat) (hY : W0123 Y) (hR : W0123 R) (c r : Nat) : ∀ p, p ≤ c → p ≤ r →
    R2 (hd QABC.«PR» (Y ++ 1 :: O[c] ++ 1 :: O[r]) (1 :: R))
      (hd QABC.«PR» (Y ++ 1 :: O[c - p] ++ Z[p] ++ 1 :: O[r - p]) (Z[p] ++ 1 :: R))
  | 0, _, _ => by simpa using R2.refl _
  | p + 1, h1, h2 => by
    have ih := prLoop Y R hY hR c r p (by omega) (by omega)
    have h := prPair Y R (c - p - 1) p (r - p - 1) p hY hR
    rw [show c - p = c - p - 1 + 1 by omega, show r - p = r - p - 1 + 1 by omega] at ih
    rw [show c - (p + 1) = c - p - 1 by omega, show r - (p + 1) = r - p - 1 by omega]
    cnorm
    exact ih.trans h

theorem hd_zeros (q : Nat) (A R L : List Nat) (hL : ∀ x ∈ L, x = 0) : hd q A (R ++ L) = hd q A R := by
  rw [List.eq_replicate_iff.2 ⟨rfl, hL⟩, hd_B]

theorem hd_cons_zeros (q : Nat) (A L : List Nat) (a : Nat) (hL : ∀ x ∈ L, x = 0) :
    hd q A (a :: L) = hd q A [a] := hd_zeros q A [a] L hL

/-- `c ≤ r`: no output; erase and go on. -/
theorem checkLe (a b c r G H : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) (hcr : c ≤ r) :
    R2 (hd QABC.«PR» (1 :: O[a] ++ 1 :: O[b] ++ 1 :: O[c] ++ 1 :: O[r]) (1 :: B[G + 1] ++ 3 :: 1 :: B[H + 1] ++ [3, 1]))
      (lay (nxt a b).1 (nxt a b).2) := by
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have hY : W0123 (1 :: O[a] ++ 1 :: O[b + 1]) := by simp
  have h1 := prLoop (1 :: O[a] ++ 1 :: O[b + 1]) (B[G + 1] ++ 3 :: 1 :: B[H + 1] ++ [3, 1]) hY (by simp) c r c
    (Nat.le_refl _) hcr
  have hf := finish a (b + 1) 0 ha (by omega)
  rw [show hd QABC.«N2» (1 :: O[a] ++ 1 :: O[b + 1]) (1 :: B[0]) =
      hd QABC.«N2» (1 :: O[a] ++ 1 :: O[b + 1]) [1] by simp] at hf
  rcases Nat.lt_or_ge c r with l | l
  · have h2 := prCExh (1 :: O[a] ++ 1 :: O[b + 1]) (B[G + 1] ++ 3 :: 1 :: B[H + 1] ++ [3, 1]) c (r - c - 1) c hY (by simp)
    have h3 := sk (1 :: O[a] ++ 1 :: O[b]) c (r - c - 1) (c + 1) G H (by simp)
    rw [show r - c = r - c - 1 + 1 by omega] at h1
    rw [show (1 :: O[a] ++ 1 :: O[b]) ++ [3] = 1 :: O[a] ++ 1 :: O[b + 1] by simp [List.replicate_succ']] at h3
    rw [hd_cons_zeros _ _ _ _ (by intro x hx; simp at hx; omega)] at h3
    simp only [Nat.sub_self] at h1
    cnorm
    exact h1.trans (h2.trans (h3.trans hf))
  · obtain rfl : c = r := by omega
    have h2 := prEq (1 :: O[a] ++ 1 :: O[b + 1]) (B[G + 1] ++ 3 :: 1 :: B[H + 1] ++ [3, 1]) c c hY (by simp)
    have h3 := sk (1 :: O[a] ++ 1 :: O[b]) c 0 c G H (by simp)
    rw [show (1 :: O[a] ++ 1 :: O[b]) ++ [3] = 1 :: O[a] ++ 1 :: O[b + 1] by simp [List.replicate_succ']] at h3
    rw [hd_cons_zeros _ _ _ _ (by intro x hx; simp at hx; omega)] at h3
    simp only [Nat.sub_self] at h1
    cnorm
    exact h1.trans (h2.trans (h3.trans hf))

/-- `c > r`: to the power loop, `L = R = 1`, the cursor at `r[0]`. -/
theorem checkGt (Y R : List Nat) (hY : W0123 Y) (hR : W0123 R) (c r : Nat) (hr : 1 ≤ r) (hrc : r < c) :
    R2 (hd QABC.«PR» (Y ++ 1 :: O[c] ++ 1 :: O[r]) (1 :: R))
      (hdR QABC.«MA» (Y ++ 1 :: O[c] ++ 1 :: 2 :: O[r - 1] ++ [1]) R) := by
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, c = i + 1 + (r + 1) := ⟨c - (r + 1) - 1, by omega⟩
  have h1 := prLoop Y R hY hR (i + 1 + (r + 1)) (r + 1) (r + 1) (by omega) (Nat.le_refl _)
  have h2 := prGt Y R i (r + 1) r hY hR
  rw [show i + 1 + (r + 1) - (r + 1) = i + 1 by omega, Nat.sub_self] at h1
  simp only [Nat.add_sub_cancel]
  cnorm
  exact h1.trans h2

/-! ## The power loop -/

theorem w123_of_w13 {w : List Nat} (h : W13 w) : W123 w := fun a ha => by
  have := h a ha; simp [S13] at this; simp [S123]; omega

theorem w0_of_w13 {w : List Nat} (h : W13 w) : W0123 w := fun a ha => by
  have := h a ha; simp [S13] at this; simp [S0123]; omega

/-- The work area past the cursor: `L = 1^l` after a gap `g`, `R = 1^s` after a gap `h`, the
product so far `1^t`. -/
def T (g l h s t : Nat) : List Nat := B[g] ++ O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t]

@[simp] theorem w0_T (g l h s t : Nat) : W0123 (T g l h s t) := by simp [T]

theorem takeAny (X Yw : List Nat) (hX : W0123 X) (hY : W13 Yw) (j g l h s t : Nat) :
    R2 (hdR QABC.«MA» (X ++ 2 :: O[j] ++ 1 :: Yw) (0 :: B[g] ++ 3 :: O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t]))
      (hdR QABC.«ME» (X ++ [3]) (O[j] ++ 1 :: Yw ++ 0 :: B[g] ++ 0 :: O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t] ++ [3])) := by
  cases l with
  | zero => have h := mTakeLast X Yw j g h s t hX hY; cnorm; exact h
  | succ l => have h := mTake X Yw j g l h s t hX hY; cnorm; exact h

theorem advAny (X Yw : List Nat) (hX : W0123 X) (hY : W13 Yw) (j g l h s t : Nat) :
    R2 (hdR QABC.«ME» X (3 :: O[j] ++ 1 :: Yw ++ 0 :: B[g] ++ O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t]))
      (hdR QABC.«ME» (X ++ [3]) (O[j] ++ 1 :: Yw ++ 0 :: B[g] ++ O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t] ++ [3])) := by
  cases l with
  | zero => have h := mAdvE X Yw j g h s t hX hY; cnorm; exact h
  | succ l => have h := mAdv X Yw j g l h s t hX hY; cnorm; exact h

theorem advLoop (Yw : List Nat) (hY : W13 Yw) (g l h s : Nat) : ∀ k (X : List Nat) t, W0123 X →
    R2 (hdR QABC.«ME» X (O[k] ++ 1 :: Yw ++ 0 :: B[g] ++ O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t]))
      (hdR QABC.«ME» (X ++ O[k]) (1 :: Yw ++ 0 :: B[g] ++ O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t + k]))
  | 0, X, t, _ => by simpa using R2.refl _
  | k + 1, X, t, hX => by
    have h1 := advAny X Yw hX hY k g l h s t
    have h2 := advLoop Yw hY g l h s k (X ++ [3]) (t + 1) (by simp [hX])
    rw [show t + (k + 1) = t + 1 + k by omega]
    cnorm
    exact h1.trans h2

/-- One unit of `L` multiplied by the cursor's block `1^(j+1)`. -/
theorem mulUnit (X Yw : List Nat) (hX : W0123 X) (hY : W13 Yw) (j g l h s t : Nat) :
    R2 (hdR QABC.«MA» (X ++ 1 :: 2 :: O[j] ++ 1 :: Yw) (T (g + 1) (l + 1) h s t))
      (hdR QABC.«MA» (X ++ 1 :: 2 :: O[j] ++ 1 :: Yw) (T (g + 2) l h s (t + j + 1))) := by
  have h1 := takeAny (X ++ [1]) Yw (by simp [hX]) hY j g l h s t
  have h2 := advLoop Yw hY (g + 1) l h s j (X ++ [1, 3]) (t + 1) (by simp [hX])
  have h3 := mWrap X (Yw ++ 0 :: B[g + 1] ++ O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t + 1 + j]) j hX
    (by simp [w0_of_w13 hY])
  have h4 := maSkip (X ++ [1, 2]) (O[j] ++ 1 :: Yw) (B[g + 1] ++ O[l] ++ 1 :: B[h] ++ O[s] ++ 1 :: O[t + 1 + j])
    (by simp [hX]) (by simp [w123_of_w13 hY]) (by simp)
  unfold T
  rw [show t + j + 1 = t + 1 + j by omega]
  cnorm
  exact h1.trans (h2.trans (h3.trans h4))

/-- All of `L` multiplied: `t := t + l (j + 1)`. -/
theorem mulAll (X Yw : List Nat) (hX : W0123 X) (hY : W13 Yw) (j h s : Nat) : ∀ l g t,
    R2 (hdR QABC.«MA» (X ++ 1 :: 2 :: O[j] ++ 1 :: Yw) (T (g + 1) l h s t))
      (hdR QABC.«MA» (X ++ 1 :: 2 :: O[j] ++ 1 :: Yw) (T (g + 1 + l) 0 h s (t + l * (j + 1))))
  | 0, g, t => by simpa using R2.refl _
  | l + 1, g, t => by
    have h1 := mulUnit X Yw hX hY j g l h s t
    have h2 := mulAll X Yw hX hY j h s l (g + 1) (t + j + 1)
    rw [show g + 1 + 1 = g + 2 by omega, show g + 2 + l = g + 1 + (l + 1) by omega,
      show t + j + 1 + l * (j + 1) = t + (l + 1) * (j + 1) by rw [Nat.succ_mul]; omega] at h2
    exact h1.trans h2

/-- `L` multiplied by `c`: to `r`, `(L, R) := (R, L c)`. -/
theorem doneC (Y : List Nat) (hY : W0123 Y) (c r g h s t : Nat) :
    R2 (hdR QABC.«MA» (Y ++ 1 :: 2 :: O[c] ++ 1 :: O[r + 1] ++ [1]) (T (g + 1) 0 h s t))
      (hdR QABC.«MA» (Y ++ 1 :: O[c + 1] ++ 1 :: 2 :: O[r] ++ [1]) (T (g + h + 2) s 0 t 0)) := by
  have h1 := mDoneC Y c r g h s t hY
  have h2 := maSkip (Y ++ [1, 3]) (O[c] ++ 1 :: 2 :: O[r] ++ [1]) (B[g] ++ 0 :: B[h] ++ O[s] ++ 1 :: O[t] ++ [1])
    (by simp [hY]) (by simp) (by simp)
  unfold T
  cnorm
  exact h1.trans h2

/-- `L` multiplied by `r`: to `c`, `(L, R) := (R, L r)`, the beep. -/
theorem doneR (Y : List Nat) (hY : W0123 Y) (c r g h s t : Nat) :
    OR (hdR QABC.«MA» (Y ++ 1 :: O[c + 2] ++ 1 :: 2 :: O[r] ++ [1]) (T (g + 1) 0 h s t))
      (hdR QABC.«CG1» (Y ++ [1, 2, 3]) (O[c] ++ 1 :: O[r + 1] ++ 1 :: B[g + h + 2] ++ O[s] ++ 1 :: O[t] ++ [1])) 1 := by
  have h1 := mDoneR Y c r g h s t hY
  have h2 := OR.beep (Y ++ [1, 2]) (O[c] ++ 1 :: 3 :: O[r] ++ 1 :: 0 :: B[g] ++ 0 :: B[h] ++ O[s] ++ 1 :: O[t] ++ [1])
  unfold T
  cnorm
  have := (OR.of_R2 h1).trans h2
  rw [Nat.zero_add] at this
  exact this

/-- Before a compare: the cursor at `c[0]` (`c = c + 2`, `r = r + 1` here), `L = 1^P` after a gap
`g + 1`, `R = 1^Q`. -/
def cg (Y : List Nat) (c r g P Q : Nat) : ZC :=
  hdR QABC.«CG1» (Y ++ [1, 2, 3]) (O[c] ++ 1 :: O[r + 1] ++ 1 :: B[g + 1] ++ O[P] ++ 1 :: O[Q] ++ [1])

theorem clLoop (Xc : List Nat) (hX : W0123 Xc) (P Q : Nat) : ∀ p, p + 1 ≤ P → p + 1 ≤ Q →
    R2 (hdR QABC.«CL1» (Xc ++ [2]) (O[P - 1] ++ 1 :: 2 :: O[Q - 1] ++ [1]))
      (hdR QABC.«CL1» (Xc ++ Z[p + 1]) (O[P - (p + 1)] ++ 1 :: Z[p + 1] ++ O[Q - (p + 1)] ++ [1]))
  | 0, _, _ => by simpa using R2.refl _
  | p + 1, h1, h2 => by
    have ih := clLoop Xc hX P Q p (by omega) (by omega)
    have h := clStep (Xc ++ Z[p + 1]) (P - (p + 2)) 0 (p + 1) (Q - (p + 2)) (by simp [hX])
    rw [show P - (p + 1) = P - (p + 2) + 1 by omega, show Q - (p + 1) = Q - (p + 2) + 1 by omega] at ih
    rw [show p + 1 + 1 = p + 2 by omega]
    simp only [List.replicate_zero, List.nil_append] at h
    cnorm
    exact ih.trans h

/-- `L ≤ R`: unmarked, the cursor at `c[0]`, multiply again. -/
theorem cmpLe (Y : List Nat) (hY : W0123 Y) (c r g P Q : Nat) (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    R2 (cg Y c r g P Q) (hdR QABC.«MA» (Y ++ 1 :: 2 :: O[c + 1] ++ 1 :: O[r + 1] ++ [1]) (T (g + 1) P 0 Q 0)) := by
  obtain ⟨P, rfl⟩ : ∃ k, P = k + 1 := ⟨P - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, Q = P + 1 + k := ⟨Q - (P + 1), by omega⟩
  have h1 := cgStart Y (O[r + 1] ++ [1]) c g P 0 (P + k) hY (by simp)
  have hXc : W0123 (Y ++ 1 :: 2 :: 3 :: O[c] ++ 1 :: (O[r + 1] ++ [1]) ++ 0 :: B[g]) := by simp [hY]
  have h2 := clLoop _ hXc (P + 1) (P + 1 + k) P (Nat.le_refl _) (by omega)
  have h3 := clLe (Y ++ [1]) (3 :: O[c] ++ 1 :: O[r + 1] ++ [1]) g (P + 1) 0 (P + 1) k (by simp [hY]) (by simp)
  have h4 := maSkip (Y ++ [1, 2]) (3 :: O[c] ++ 1 :: O[r + 1] ++ [1])
    (B[g] ++ O[P + 1] ++ 1 :: O[P + 1] ++ O[k] ++ [1]) (by simp [hY]) (by simp) (by simp)
  rw [show P + 1 - 1 = P by omega, show P + 1 + k - 1 = P + k by omega, Nat.sub_self,
    show P + 1 + k - (P + 1) = k by omega] at h2
  unfold cg T
  simp only [List.replicate_zero, List.nil_append] at h1 h3 ⊢
  cnorm
  exact h1.trans (h2.trans (h3.trans h4))

/-- The boop configuration of a round. -/
def bpW (Y : List Nat) (c r g P Q : Nat) : List Nat :=
  Y ++ 1 :: 2 :: 3 :: O[c] ++ 1 :: O[r + 1] ++ 1 :: 0 :: B[g] ++ Z[Q + 2] ++ O[P - Q - 2] ++ 1 :: Z[Q]

/-- `L > R`: the boop state. -/
theorem cmpGt (Y : List Nat) (hY : W0123 Y) (c r g P Q : Nat) (hQP : Q + 1 < P) :
    R2 (cg Y c r g P (Q + 1)) (hdR QABC.«BOOP» (bpW Y c r g P Q) [2, 1]) := by
  obtain ⟨l, rfl⟩ : ∃ l, P = Q + 1 + l + 1 := ⟨P - (Q + 2), by omega⟩
  have h1 := cgStart Y (O[r + 1] ++ [1]) c g (Q + 1 + l) 0 Q hY (by simp)
  have hXc : W0123 (Y ++ 1 :: 2 :: 3 :: O[c] ++ 1 :: (O[r + 1] ++ [1]) ++ 0 :: B[g]) := by simp [hY]
  have h2 := clLoop _ hXc (Q + 1 + l + 1) (Q + 1) Q (by omega) (Nat.le_refl _)
  have h3 := clBoop (Y ++ 1 :: 2 :: 3 :: O[c] ++ 1 :: (O[r + 1] ++ [1]) ++ 0 :: B[g] ++ Z[Q + 1]) l 0 Q (by simp [hY])
  rw [show Q + 1 + l + 1 - 1 = Q + 1 + l by omega, show Q + 1 - 1 = Q by omega, Nat.sub_self,
    show Q + 1 + l + 1 - (Q + 1) = l + 1 by omega] at h2
  rw [← hd_snoc]
  unfold cg bpW
  rw [show Q + 1 + l + 1 - Q - 2 = l by omega]
  simp only [List.replicate_zero, List.nil_append] at h1 h2 h3 ⊢
  cnorm
  exact h1.trans (h2.trans h3)

/-- After the boop: erase the work area, the next composition. -/
theorem afterBoop (a b c r g P Q : Nat) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    R2 (hdR QABC.«CLN1» (bpW (1 :: O[a] ++ 1 :: O[b]) c r g P Q ++ [2]) [1]) (lay (nxt a b).1 (nxt a b).2) := by
  obtain ⟨b, rfl⟩ : ∃ k, b = k + 1 := ⟨b - 1, by omega⟩
  have h1 := cln (1 :: O[a] ++ 1 :: O[b]) (c + 1) (r + 1) g (Q + 2) (P - Q - 2) 0 Q (by simp)
  have hf := finish a (b + 1) 0 ha (by omega)
  rw [show hd QABC.«N2» (1 :: O[a] ++ 1 :: O[b + 1]) (1 :: B[0]) =
      hd QABC.«N2» (1 :: O[a] ++ 1 :: O[b + 1]) [1] by simp] at hf
  rw [show (1 :: O[a] ++ 1 :: O[b]) ++ [3] = 1 :: O[a] ++ 1 :: O[b + 1] by simp [List.replicate_succ'],
    hd_cons_zeros _ _ _ _ (by intro x hx; simp at hx; omega)] at h1
  unfold bpW
  simp only [List.replicate_zero, List.nil_append] at h1 ⊢
  cnorm
  exact h1.trans hf

/-- `L ≤ R`: `(L, R) := (L c, R r)`, then the beep before the next compare. -/
theorem cycle (Y : List Nat) (hY : W0123 Y) (c r g P Q : Nat) (hP : 1 ≤ P) (hPQ : P ≤ Q) :
    OR (cg Y c r g P Q) (cg Y c r (g + P + Q + 2) (P * (c + 2)) (Q * (r + 1))) 1 := by
  have h1 := cmpLe Y hY c r g P Q hP hPQ
  have h2 := mulAll Y (O[r + 1] ++ [1]) hY (by simp) (c + 1) 0 Q P g 0
  have h3 := doneC Y hY (c + 1) r (g + P) 0 Q (P * (c + 2))
  have h4 := mulAll (Y ++ 1 :: O[c + 2]) [] (by simp [hY]) (by simp) r 0 (P * (c + 2)) Q (g + P + 1) 0
  have h5 := doneR Y hY c r (g + P + 1 + Q) 0 (P * (c + 2)) (Q * (r + 1))
  rw [show g + 1 + P = g + P + 1 by omega, Nat.zero_add] at h2
  rw [show g + P + 0 + 2 = g + P + 1 + 1 by omega] at h3
  rw [Nat.zero_add] at h4
  have e : R2 (cg Y c r g P Q) (hdR QABC.«MA» (Y ++ 1 :: O[c + 2] ++ 1 :: 2 :: O[r] ++ [1])
      (T (g + P + 1 + Q + 1) 0 0 (P * (c + 2)) (Q * (r + 1)))) := by
    rw [show g + P + 1 + Q + 1 = g + P + 1 + 1 + Q by omega]
    simp only [List.append_assoc, List.cons_append] at h1 h2 h3 h4 ⊢
    exact h1.trans (h2.trans (h3.trans h4))
  have := (OR.of_R2 e).trans h5
  rw [Nat.zero_add] at this
  unfold cg
  rw [show g + P + Q + 2 + 1 = g + P + 1 + Q + 0 + 2 by omega]
  exact this

/-- From the check (`c > r`): `R := r`, the beep, the first compare `1` against `r`. -/
theorem powStart (Y : List Nat) (hY : W0123 Y) (c r G H : Nat) :
    OR (hdR QABC.«MA» (Y ++ 1 :: O[c + 2] ++ 1 :: 2 :: O[r] ++ [1]) (B[G + 1] ++ 3 :: 1 :: B[H] ++ [3, 1]))
      (cg Y c r (G + H + 2) 1 (r + 1)) 1 := by
  have h1 := mulAll (Y ++ 1 :: O[c + 2]) [] (by simp [hY]) (by simp) r H 1 1 G 0
  have h2 := doneR Y hY c r (G + 1) H 1 (r + 1)
  rw [Nat.zero_add, Nat.one_mul] at h1
  have e : R2 (hdR QABC.«MA» (Y ++ 1 :: O[c + 2] ++ 1 :: 2 :: O[r] ++ [1]) (B[G + 1] ++ 3 :: 1 :: B[H] ++ [3, 1]))
      (hdR QABC.«MA» (Y ++ 1 :: O[c + 2] ++ 1 :: 2 :: O[r] ++ [1]) (T (G + 1 + 1) 0 H 1 (r + 1))) := by
    have e2 : T (G + 1) 1 H 1 0 = B[G + 1] ++ 3 :: 1 :: B[H] ++ [3, 1] := by simp [T]
    rw [← e2]
    simp only [List.append_assoc, List.cons_append] at h1 ⊢
    exact h1
  have := (OR.of_R2 e).trans h2
  rw [Nat.zero_add] at this
  unfold cg
  rw [show G + H + 2 + 1 = G + 1 + H + 2 by omega]
  exact this

/-- The power loop from the compare `(c+2)^m` against `(r+1)^(m+1)` to the first win, at `K`. -/
theorem powLoop (Y : List Nat) (hY : W0123 Y) (c r : Nat) : ∀ N m g,
    (r + 1) ^ (m + N + 1) < (c + 2) ^ (m + N) →
    ∃ K g', m ≤ K ∧ (r + 1) ^ (K + 1) < (c + 2) ^ K ∧
      (∀ j, m ≤ j → j < K → (c + 2) ^ j ≤ (r + 1) ^ (j + 1)) ∧
      OR (cg Y c r g ((c + 2) ^ m) ((r + 1) ^ (m + 1)))
        (hdR QABC.«BOOP» (bpW Y c r g' ((c + 2) ^ K) ((r + 1) ^ (K + 1) - 1)) [2, 1]) (K - m) := by
  intro N
  induction N with
  | zero =>
    intro m g h
    simp only [Nat.add_zero] at h
    refine ⟨m, g, Nat.le_refl _, h, fun j h1 h2 => absurd h2 (by omega), ?_⟩
    have hq : 1 ≤ (r + 1) ^ (m + 1) := Nat.pow_pos (by omega)
    have := cmpGt Y hY c r g ((c + 2) ^ m) ((r + 1) ^ (m + 1) - 1) (by omega)
    rw [Nat.sub_add_cancel hq] at this
    simpa using OR.of_R2 this
  | succ N ih =>
    intro m g h
    by_cases hw : (r + 1) ^ (m + 1) < (c + 2) ^ m
    · refine ⟨m, g, Nat.le_refl _, hw, fun j h1 h2 => absurd h2 (by omega), ?_⟩
      have hq : 1 ≤ (r + 1) ^ (m + 1) := Nat.pow_pos (by omega)
      have := cmpGt Y hY c r g ((c + 2) ^ m) ((r + 1) ^ (m + 1) - 1) (by omega)
      rw [Nat.sub_add_cancel hq] at this
      simpa using OR.of_R2 this
    · have hP : 1 ≤ (c + 2) ^ m := Nat.pow_pos (by omega)
      have h1 := cycle Y hY c r g ((c + 2) ^ m) ((r + 1) ^ (m + 1)) hP (by omega)
      rw [← Nat.pow_succ, ← Nat.pow_succ] at h1
      obtain ⟨K, g', k1, k2, k3, k4⟩ := ih (m + 1) _ (by rw [show m + 1 + N = m + (N + 1) by omega]; exact h)
      refine ⟨K, g', by omega, k2, fun j h1 h2 => ?_, ?_⟩
      · rcases Nat.lt_or_ge m j with l | l
        · exact k3 j (by omega) h2
        · obtain rfl : j = m := by omega
          omega
      · have := h1.trans k4
        rw [show 1 + (K - (m + 1)) = K - m by omega] at this
        exact this

/-! ## A round -/

/-- A quiet run of at least one step. -/
def QR1 (c c' : ZC) : Prop :=
  ∃ n, 1 ≤ n ∧ zall LL c n = some c' ∧ ∀ j, j < n → ∃ y, zall LL c j = some y ∧
    y.q ≠ abcLogic.beep ∧ y.q ≠ abcLogicB.beep

theorem QR1.mk {c x c' : ZC} (h1 : QR c x) (hq : x.q ≠ c.q) (h2 : QR x c') : QR1 c c' := by
  obtain ⟨n, e1, f1⟩ := h1
  obtain ⟨m, e2, f2⟩ := h2
  have hn : 1 ≤ n := by
    rcases n with _ | n
    · have : some c = some x := e1
      cases this; exact absurd rfl hq
    · omega
  refine ⟨n + m, by omega, by rw [zall_add, e1]; exact e2, fun j hj => ?_⟩
  by_cases l : j < n
  · exact f1 j l
  · obtain ⟨y, hy, hq⟩ := f2 (j - n) (by omega)
    exact ⟨y, by rw [show j = n + (j - n) by omega, zall_add, e1]; exact hy, hq⟩

/-- A round from `c` to `c'`: quiet, or beeping `v` times up to a boop. -/
def RR (c c' : ZC) : Option Nat → Prop
  | none => QR1 c c'
  | some v => ∃ bp bp', OR c bp v ∧ bp.q = QABC.«BOOP» ∧ LL.zstep bp = some bp' ∧ QR bp' c'

theorem lay_q (a b : Nat) : (lay a b).q = QABC.«A0» := by unfold lay; rw [hd_eq]

theorem cpd_q (a b : Nat) : (cpd a b).q = QABC.«EUu» := by unfold cpd; rw [hdR_eq]

/-- One round. -/
theorem round (a b : Nat) : ∃ o, Out (a + 1) (b + 1) o ∧
    RR (lay (a + 1) (b + 1)) (lay (nxt (a + 1) (b + 1)).1 (nxt (a + 1) (b + 1)).2) o := by
  have h0 : R2 (lay (a + 1) (b + 1)) (cpd a b) := copy a b
  have hq0 : (cpd a b).q ≠ (lay (a + 1) (b + 1)).q := by rw [lay_q, cpd_q]; decide
  rcases (Classical.em (Nat.gcd (a + 1) (b + 1) = 1)).symm with hg | hg
  · exact ⟨none, fun h => hg h.1, QR1.mk (QR.of_R2 h0) hq0 (QR.of_R2 (notCoprime a b hg))⟩
  -- the coprime case: `c`, `x`, the radical
  have hA := coprime a b hg
  have hB := sumC (a + 1) (b + 1)
  have hC := prod (a + 1) (b + 1)
  have hX : W0123 (1 :: O[a + 1] ++ 1 :: O[b + 1] ++ 1 :: O[a + 1 + (b + 1)]) := by simp
  have hx : 1 ≤ (a + 1) * ((b + 1) * (a + 1 + (b + 1))) :=
    Nat.mul_pos (by omega) (Nat.mul_pos (by omega) (by omega))
  have hD := incW _ hX ((a + 1) * ((b + 1) * (a + 1 + (b + 1)))) 0 1 0 0 hx (Nat.le_refl _) (by omega) (by omega)
  obtain ⟨r, d, g, pd, sq, hr, hrd, hd2, hE⟩ := radLoop _ hX _ hx (((a + 1) * ((b + 1) * (a + 1 + (b + 1)))) + 1)
    0 0 (by omega) (fun m h1 h2 => absurd h2 (by omega))
  have hrad : ZC.rad ((a + 1) * (b + 1) * (a + 1 + (b + 1))) = r := by
    rw [Nat.mul_assoc]; exact rad_eq hx hr pd sq
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
  have hF := tmW _ hX r g e hrd
  have e1 : R2 (lay (a + 1) (b + 1)) (cpd a b) := h0
  have e2 : R2 (cpd a b) (hd QABC.«PR» (1 :: O[a + 1] ++ 1 :: O[b + 1] ++ 1 :: O[a + 1 + (b + 1)] ++ 1 :: O[r])
      (1 :: B[g + e + 1] ++ 3 :: 1 :: B[e + 1] ++ [3, 1])) := by
    have := hA.trans (hB.trans hC)
    rw [show X0 (a + 1) (b + 1) (a + 1 + (b + 1)) ++ O[(a + 1) * ((b + 1) * (a + 1 + (b + 1)))] ++ [1] =
      (1 :: O[a + 1] ++ 1 :: O[b + 1] ++ 1 :: O[a + 1 + (b + 1)]) ++ 1 ::
        O[(a + 1) * ((b + 1) * (a + 1 + (b + 1)))] ++ [1] by simp [X0]] at this
    exact this.trans (hD.trans (hE.trans (by simpa only [List.append_assoc, List.cons_append] using hF)))
  rcases (Nat.lt_or_ge r (a + 1 + (b + 1))).symm with hge | hlt
  · refine ⟨none, fun h => by rw [hrad] at h; omega, QR1.mk (QR.of_R2 e1) hq0 (QR.of_R2 (e2.trans ?_))⟩
    simpa only [List.append_assoc, List.cons_append] using checkLe (a + 1) (b + 1) _ r (g + e) e (by omega) (by omega) hge
  -- `c > r`: the power loop
  obtain ⟨r, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  have hY : W0123 (1 :: O[a + 1] ++ 1 :: O[b + 1]) := by simp
  have hG := checkGt _ (B[g + e + 1] ++ 3 :: 1 :: B[e + 1] ++ [3, 1]) hY (by simp) (a + 1 + (b + 1)) (r + 1) (by omega) hlt
  rw [show a + 1 + (b + 1) = a + b + 2 by omega, Nat.add_sub_cancel] at hG
  have hH := powStart _ hY (a + b) r (g + e) (e + 1)
  obtain ⟨N, hN⟩ := exists_gt (a + b + 2) (r + 1) (by omega) (by omega)
  obtain ⟨K, g', -, k2, k3, k4⟩ := powLoop _ hY (a + b) r N 0 (g + e + (e + 1) + 2) (by simpa using hN)
  rw [Nat.pow_zero, Nat.zero_add, Nat.pow_one, Nat.sub_zero] at k4
  refine ⟨some (K + 1), ⟨hg, by omega, ?_, fun j hj => ?_⟩,
    hdR QABC.«BOOP» (bpW (1 :: O[a + 1] ++ 1 :: O[b + 1]) (a + b) r g' ((a + b + 2) ^ K) ((r + 1) ^ (K + 1) - 1)) [2, 1],
    _, ?_, by rw [hdR_eq], boop_step _ _, QR.of_R2 ?_⟩
  · rw [hrad, show a + 1 + (b + 1) = a + b + 2 by omega]; simpa using k2
  · rw [hrad, show a + 1 + (b + 1) = a + b + 2 by omega]; exact k3 j (Nat.zero_le _) (by omega)
  · have := (OR.of_R2 (e1.trans (e2.trans ?_))).trans (hH.trans k4)
    · rw [show 0 + (1 + K) = K + 1 by omega] at this; exact this
    · rw [show a + 1 + (b + 1) = a + b + 2 by omega]
      have e3 : B[g + e + 1] = B[g + e] ++ [0] := by simp [List.replicate_succ']
      simpa only [List.append_assoc, List.cons_append, e3] using hG
  · have := afterBoop (a + 1) (b + 1) (a + b) r g' ((a + b + 2) ^ K) ((r + 1) ^ (K + 1) - 1) (by omega) (by omega)
    simpa only [List.append_assoc] using this

end ZP.AB
