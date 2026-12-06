module

public import ZP.Cryptid.ErdosStrausSeg
public import ZP.Cryptid.CertErdosStraus

@[expose] public section

/-!
# The Erdős–Straus machine halts iff some `n ≥ 2` has no `4 / n = 1 / x + 1 / y + 1 / z`

`erdosStrausLogic` (`cryptids/erdosstraus.py`) keeps `R M A M S M N M Bb M Q`: `R` the signed
`D = a y - b` (`-D` zeros or `D` ones), `A = a = 4 x - n`, `S = n²`, `N = n`, `Bb = b = n x`,
`Q = b y`. For `n = 2, 3, …` it tries `x = n, n - 1, …` while `a ≥ 1`, and for each `x` the
`y = 1, 2, …` while `D ≤ b`: `0 < D` and `D ∣ b y` is a solution (`z = b y / D`, the next `n`); `a ≤ 4`
after the last `x` is the specified halt. With `x ≤ y ≤ z` every solution is one of these. The
segments are `ZP/Cryptid/ErdosStrausSeg.lean` (`formal/scripts/gen_erdosstraus.py`).
-/

namespace ZP.ES

open ZP.Cry

/-- List normal form. -/
macro "cnorm" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
  List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm] at *)

macro "wt" : tactic => `(tactic| repeat (first
  | exact W123.nil | exact W13.nil | assumption | exact W13.w ‹_› | exact W123.rep (by decide)
  | exact W13.rep (by decide) | refine W13.app ?_ ?_ | refine W123.app ?_ ?_
  | refine W13.cons (by decide) ?_ | refine W123.cons (by decide) ?_))

theorem rep_add {α : Type} (m k : Nat) (x : α) :
    List.replicate (m + k) x = List.replicate m x ++ List.replicate k x :=
  List.replicate_append_replicate.symm

theorem rep_succ_add {α : Type} (m k : Nat) (x : α) :
    List.replicate (m + k + 1) x = x :: (List.replicate m x ++ List.replicate k x) := by
  rw [List.replicate_succ, rep_add]

theorem rep_succ_add2 {α : Type} (m k : Nat) (x : α) :
    List.replicate (m + k + 2) x = x :: x :: (List.replicate m x ++ List.replicate k x) := by
  rw [List.replicate_succ, List.replicate_succ, rep_add]

/-! ## The `n`-step: `S += 2 n + 1`, `n += 1`, `A := 3 n`, `Bb := S` -/

theorem gLoop : ∀ k i j u, ∃ i' j', i' + j' = i + j + 2 * k ∧
    LL.Reach (hdR QErdosStraus.«G1» (List.replicate i 3)
        (List.replicate j 3 ++ 1 :: (List.replicate u 2 ++ List.replicate k 3 ++ [1])))
      (hdR QErdosStraus.«G1» (List.replicate i' 3)
        (List.replicate j' 3 ++ 1 :: (List.replicate (u + k) 2 ++ [1]))) := by
  intro k
  induction k with
  | zero => intro i j u; exact ⟨i, j, by omega, by simpa using LTM.Reach.refl LL _⟩
  | succ k ih =>
    intro i j u
    obtain ⟨i', j', hs, h2⟩ := ih 1 (i + j + 1) (u + 1)
    refine ⟨i', j', by omega, ?_⟩
    have h1 := gUnit i j u k
    rw [show u + 1 + k = u + (k + 1) by omega] at h2
    rw [rep_succ_add i j] at h2
    cnorm
    exact h1.trans h2

/-- The `G` phase: `n` to `n + 1`, `S = s + 1` to `S + 2 n + 1`. -/
theorem gPhase (s n : Nat) :
    LL.Reach (hdR QErdosStraus.«G1» [3] (List.replicate s 3 ++ 1 :: (List.replicate n 3 ++ [1])))
      (hd QErdosStraus.«H0» (List.replicate (s + 2 * n + 2) 3 ++ 1 :: List.replicate (n + 1) 3) [1]) := by
  obtain ⟨i', j', hs, h1⟩ := gLoop n 1 s 0
  have h2 := gDone i' j' n
  rw [Nat.zero_add] at h1
  rw [show s + 2 * n + 2 = i' + j' + 1 by omega, rep_succ_add i' j']
  cnorm
  exact h1.trans h2

theorem hLoop (s : Nat) : ∀ k i j m, ∃ i' j', i' + j' = i + j + 3 * k ∧
    LL.Reach (hdR QErdosStraus.«H1» (List.replicate i 3)
        (List.replicate j 3 ++ 1 :: (List.replicate s 3 ++ 1 :: (List.replicate m 2 ++ List.replicate k 3 ++ [1]))))
      (hdR QErdosStraus.«H1» (List.replicate i' 3)
        (List.replicate j' 3 ++ 1 :: (List.replicate s 3 ++ 1 :: (List.replicate (m + k) 2 ++ [1])))) := by
  intro k
  induction k with
  | zero => intro i j m; exact ⟨i, j, by omega, by simpa using LTM.Reach.refl LL _⟩
  | succ k ih =>
    intro i j m
    obtain ⟨i', j', hs, h2⟩ := ih 1 (i + j + 2) (m + 1)
    refine ⟨i', j', by omega, ?_⟩
    have h1 := hUnit i j s m k
    rw [show m + 1 + k = m + (k + 1) by omega] at h2
    rw [rep_succ_add2 i j] at h2
    cnorm
    exact h1.trans h2

/-- The `H` phase: `A := 3 n`. -/
theorem hPhase (s u : Nat) :
    LL.Reach (hd QErdosStraus.«H0» (List.replicate s 3 ++ 1 :: List.replicate (u + 1) 3) [1])
      (hdR QErdosStraus.«J1» [1] (List.replicate (3 * (u + 1)) 3 ++ 1 :: (List.replicate s 3 ++ 1 ::
        (List.replicate (u + 1) 3 ++ [1])))) := by
  have h1 := hStart s u
  obtain ⟨i', j', hs, h2⟩ := hLoop s u 1 2 1
  have h3 := hDone i' j' s (1 + u)
  rw [Nat.add_comm 1 u] at h2 h3
  rw [show 3 * (u + 1) = i' + j' by omega, rep_add i' j']
  cnorm
  exact h1.trans (h2.trans h3)

theorem jLoop (a n : Nat) : ∀ k m b,
    LL.Reach (hdR QErdosStraus.«J1» [1] (List.replicate a 3 ++ 1 :: (List.replicate m 2 ++ List.replicate k 3 ++
        1 :: (List.replicate n 3 ++ 1 :: List.replicate b 3))))
      (hdR QErdosStraus.«J1» [1] (List.replicate a 3 ++ 1 :: (List.replicate (m + k) 2 ++
        1 :: (List.replicate n 3 ++ 1 :: List.replicate (b + k) 3)))) := by
  intro k
  induction k with
  | zero => intro m b; simpa using LTM.Reach.refl LL _
  | succ k ih =>
    intro m b
    have h1 := jUnit a m k n b
    have h2 := ih (m + 1) (b + 1)
    rw [show m + 1 + k = m + (k + 1) by omega, show b + 1 + k = b + (k + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- The start of `x`: `R` empty, `A = a`, `S`, `N = n`, `Bb = b`. -/
def cfgK (a S n b : Nat) : ZC :=
  hd QErdosStraus.«K2» (1 :: (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 ::
    (List.replicate n 3 ++ 1 :: List.replicate b 3)))) [1]

/-- The `n`-step, `S = s + 1`: `G1` on the second unit of `S`. -/
def cfgG (s n : Nat) : ZC := hdR QErdosStraus.«G1» [3] (List.replicate s 3 ++ 1 :: (List.replicate n 3 ++ [1]))

/-- After the `G` phase: `A := 3 n`, `Bb := S`. -/
theorem nStepH (s n : Nat) :
    LL.Reach (hd QErdosStraus.«H0» (List.replicate (s + 2 * n + 2) 3 ++ 1 :: List.replicate (n + 1) 3) [1])
      (cfgK (3 * (n + 1)) (s + 2 * n + 2) (n + 1) (s + 2 * n + 2)) := by
  have h2 := hPhase (s + 2 * n + 2) n
  have h3 := jLoop (3 * (n + 1)) (n + 1) (s + 2 * n + 1 + 1) 0 0
  have h4 := jDone (3 * (n + 1)) (s + 2 * n + 1 + 1) (n + 1) (s + 2 * n + 1)
  simp only [Nat.zero_add] at h3
  rw [show s + 2 * n + 2 = s + 2 * n + 1 + 1 from rfl] at h2 ⊢
  unfold cfgK
  cnorm
  exact h2.trans (h3.trans h4)

/-- A run of at least one step. -/
def Reach1 (c c' : ZC) : Prop := ∃ k, 0 < k ∧ LL.zrun k c = some c'

theorem Reach1.of {a b c : ZC} (h1 : LL.Reach a b) (hq : a.q ≠ b.q) (h2 : LL.Reach b c) : Reach1 a c := by
  obtain ⟨n, hn, e1⟩ := reach_pos h1 hq
  obtain ⟨m, e2⟩ := h2
  exact ⟨n + m, by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

/-- The `n`-step to the first `x = n + 1`. -/
theorem nStep (s n : Nat) :
    Reach1 (cfgG s n) (cfgK (3 * (n + 1)) (s + 2 * n + 2) (n + 1) (s + 2 * n + 2)) :=
  Reach1.of (gPhase s n) (by show QErdosStraus.«G1» ≠ QErdosStraus.«H0»; decide) (nStepH s n)

/-! ## `R := -b` -/

theorem kLoop (X : List Nat) (hX : W123 X) : ∀ c r d,
    LL.Reach (hd QErdosStraus.«K2» (List.replicate r 2 ++ X ++ 1 :: List.replicate c 3) (List.replicate d 2 ++ [1]))
      (hd QErdosStraus.«K2» (List.replicate (r + c) 2 ++ X ++ [1]) (List.replicate (d + c) 2 ++ [1])) := by
  intro c
  induction c with
  | zero => intro r d; simpa using LTM.Reach.refl LL _
  | succ c ih =>
    intro r d
    have h1 := kUnit (List.replicate r 2 ++ X) c d (by wt)
    have h2 := ih (r + 1) (d + 1)
    rw [show r + 1 + c = r + (c + 1) by omega, show d + 1 + c = d + (c + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- `R`: `u` zeros (`D = -u`) or `v` ones (`D = v`). -/
def Rt (u v : Nat) : List Nat := List.replicate u 2 ++ List.replicate v 3

/-- The start of a `y`-step: `R = Rt u v`, `Q = q`. -/
def cY (a S n b u v q : Nat) : ZC :=
  hdR QErdosStraus.«Y2» (Rt u v ++ [1]) (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 ::
    (List.replicate n 3 ++ 1 :: (List.replicate b 3 ++ 1 :: List.replicate q 3))))

/-- `R := -b`, the first `y`-step. -/
theorem kPhase (a S n b : Nat) : LL.Reach (cfgK a S n b) (cY a S n b b 0 0) := by
  have h1 := kLoop (1 :: (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: List.replicate n 3))) (by wt)
    b 0 0
  have h2 := kDone (List.replicate b 2 ++ 1 :: (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 ::
    List.replicate n 3))) b (by wt)
  have h3 := y0Walk (List.replicate b 2 ++ 1 :: (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 ::
    (List.replicate n 3 ++ 1 :: List.replicate b 3)))) [1] (by wt) (by wt)
  have h4 := y1Neg (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ 1 ::
    (List.replicate b 3 ++ [1])))) b (by wt)
  simp only [Nat.zero_add] at h1
  unfold cfgK cY Rt
  cnorm
  exact h1.trans (h2.trans (h3.trans h4))

/-! ## The `y`-step: `R += a`, `Q += b` -/

theorem aLoop (T : List Nat) (hT : W13 T) : ∀ j u v i, (u = 0 ∨ v = 0) →
    LL.Reach (hdR QErdosStraus.«Y2» (Rt u v ++ 1 :: List.replicate i 2) (List.replicate j 3 ++ T))
      (hdR QErdosStraus.«Y2» (Rt (u - j) (v + (j - u)) ++ 1 :: List.replicate (i + j) 2) T) := by
  intro j
  induction j with
  | zero => intro u v i _; simpa using LTM.Reach.refl LL _
  | succ j ih =>
    intro u v i huv
    rcases u with _ | r
    · rcases v with _ | p
      · have h1 := y2Zero (List.replicate j 3 ++ T) i (by wt)
        have h2 := ih 0 1 (i + 1) (Or.inl rfl)
        rw [show 0 - (j + 1) = 0 - j by omega, show 0 + (j + 1 - 0) = 1 + (j - 0) by omega,
          show i + (j + 1) = i + 1 + j by omega]
        simp only [Rt] at h2 ⊢
        cnorm
        exact h1.trans h2
      · have h1 := y2Pos (List.replicate j 3 ++ T) p i (by wt)
        have h2 := ih 0 (p + 2) (i + 1) (Or.inl rfl)
        rw [show 0 - (j + 1) = 0 - j by omega, show p + 1 + (j + 1 - 0) = p + 2 + (j - 0) by omega,
          show i + (j + 1) = i + 1 + j by omega]
        simp only [Rt] at h2 ⊢
        cnorm
        exact h1.trans h2
    · obtain rfl : v = 0 := by omega
      have h1 := y2Neg (List.replicate j 3 ++ T) r i (by wt)
      have h2 := ih r 0 (i + 1) (Or.inr rfl)
      rw [show r + 1 - (j + 1) = r - j by omega, show 0 + (j + 1 - (r + 1)) = 0 + (j - r) by omega,
        show i + (j + 1) = i + 1 + j by omega]
      simp only [Rt] at h2 ⊢
      cnorm
      exact h1.trans h2

theorem zLoop (Y : List Nat) (hY : W123 Y) : ∀ c d q,
    LL.Reach (hd QErdosStraus.«Z2» (Y ++ 1 :: List.replicate c 3) (List.replicate d 2 ++ 1 :: List.replicate q 3))
      (hd QErdosStraus.«Z2» (Y ++ [1]) (List.replicate (d + c) 2 ++ 1 :: List.replicate (q + c) 3)) := by
  intro c
  induction c with
  | zero => intro d q; simpa using LTM.Reach.refl LL _
  | succ c ih =>
    intro d q
    have h1 := zUnit Y c d q hY
    have h2 := ih (d + 1) (q + 1)
    rw [show d + 1 + c = d + (c + 1) by omega, show q + 1 + c = q + (c + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- After `R += a`, `Q += b`: the sign of `R`. -/
def cW (a S n b u v q : Nat) : ZC :=
  hdR QErdosStraus.«W1» [] (Rt u v ++ 1 :: (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 ::
    (List.replicate n 3 ++ 1 :: (List.replicate b 3 ++ 1 :: List.replicate q 3)))))

theorem yAdd (a S n b u v q : Nat) (huv : u = 0 ∨ v = 0) :
    LL.Reach (cY a S n b u v q) (cW a S n b (u - a) (v + (a - u)) (q + b)) := by
  have hR : W123 (Rt (u - a) (v + (a - u))) := by unfold Rt; wt
  have h1 := aLoop (1 :: (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ 1 :: (List.replicate b 3 ++ 1 ::
    List.replicate q 3)))) (by wt) a u v 0 huv
  have h2 := y2End (Rt (u - a) (v + (a - u))) (List.replicate S 3 ++ 1 :: List.replicate n 3) a b q hR (by wt)
  have h3 := zLoop (Rt (u - a) (v + (a - u)) ++ 1 :: (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 ::
    List.replicate n 3))) (by wt) b 0 q
  have h4 := zEnd (Rt (u - a) (v + (a - u)) ++ 1 :: (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 ::
    List.replicate n 3))) b (q + b) (by wt)
  simp only [Nat.zero_add] at h1 h3
  unfold cY cW
  cnorm
  exact h1.trans (h2.trans (h3.trans h4))

/-! ## `D` against `b` -/

theorem cIter (V : List Nat) (q : Nat) (hV : W13 V) : ∀ k i j c d,
    LL.Reach (hdR QErdosStraus.«C2» (List.replicate i 2 ++ [2]) (List.replicate (j + k) 3 ++ 1 :: (V ++ 1 ::
        (List.replicate (c + k) 3 ++ List.replicate d 2 ++ 1 :: List.replicate q 3))))
      (hdR QErdosStraus.«C2» (List.replicate (i + k) 2 ++ [2]) (List.replicate j 3 ++ 1 :: (V ++ 1 ::
        (List.replicate c 3 ++ List.replicate (d + k) 2 ++ 1 :: List.replicate q 3)))) := by
  intro k
  induction k with
  | zero => intro i j c d; simpa using LTM.Reach.refl LL _
  | succ k ih =>
    intro i j c d
    have h1 := cUnit V i (j + k) (c + k) d q hV
    have h2 := ih (i + 1) j c (d + 1)
    rw [show i + 1 + k = i + (k + 1) by omega, show d + 1 + k = d + (k + 1) by omega] at h2
    rw [show j + (k + 1) = j + k + 1 from rfl, show c + (k + 1) = c + k + 1 from rfl]
    cnorm
    exact h1.trans h2

/-- `R` and `Q` erased by the next `x`. -/
def cfgX (a S n b q i j : Nat) : ZC :=
  hdR QErdosStraus.«XR» (List.replicate i 2 ++ 2 :: (List.replicate j 3 ++ 1 :: (List.replicate a 3 ++ 1 ::
    (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ [1])))))
    (List.replicate b 2 ++ 1 :: List.replicate q 3)

/-- The test `D ∣ Q`, `Q = q`, `D = p + 1`. -/
def cT (D a S n b e u k : Nat) : ZC :=
  hd QErdosStraus.«T1» (List.replicate e 2 ++ List.replicate (D - e) 3 ++ 1 :: (List.replicate a 3 ++ 1 ::
    (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ 1 :: (List.replicate b 3 ++ 1 ::
      (List.replicate u 2 ++ List.replicate k 3)))))) []

/-- `D = p + 1 > b`: the next `x`; `D ≤ b`: the test. -/
theorem cPhase (a S n b p q : Nat) :
    (b ≤ p → ∃ i j, LL.Reach (cW a S n b 0 (p + 1) q) (cfgX a S n b q i j)) ∧
    (p < b → LL.Reach (cW a S n b 0 (p + 1) q) (cT (p + 1) a S n b 0 0 q)) := by
  have hV : W13 (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: List.replicate n 3)) := by wt
  have h0 := w1Pos (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: List.replicate n 3)) p b q hV
  refine ⟨fun h => ⟨b, p - b, ?_⟩, fun h => ?_⟩
  · have h1 := cIter _ q hV b 0 (p - b) 0 0
    have h2 := cBig (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: List.replicate n 3)) b (p - b) b q hV
    rw [Nat.sub_add_cancel h] at h1
    simp only [Nat.zero_add] at h1
    unfold cW cfgX Rt
    cnorm
    exact h0.trans (h1.trans h2)
  · obtain ⟨c, rfl⟩ : ∃ c, b = p + c + 1 := ⟨b - p - 1, by omega⟩
    have h1 := cIter _ q hV p 0 0 (c + 1) 0
    have h2 := cLe (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: List.replicate n 3)) p c p q hV
    rw [show c + 1 + p = p + c + 1 by omega] at h1
    simp only [Nat.zero_add] at h1
    unfold cW cT Rt
    rw [Nat.sub_zero, show p + c + 1 = c + p + 1 by omega, rep_succ_add c p]
    rw [show p + c + 1 = c + p + 1 by omega, rep_succ_add c p] at h0 h1
    cnorm
    exact h0.trans (h1.trans h2)

/-! ## `D ∣ Q` -/

theorem tLoop (D a S n b : Nat) (hD : 1 ≤ D) : ∀ k e u, e < D →
    LL.Reach (cT D a S n b e u k) (cT D a S n b ((e + k) % D) (u + k) 0) := by
  have hW : W13 (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ 1 ::
    List.replicate b 3))) := by wt
  intro k
  induction k with
  | zero => intro e u he; rw [Nat.add_zero, Nat.add_zero, Nat.mod_eq_of_lt he]; exact LTM.Reach.refl LL _
  | succ k ih =>
    intro e u he
    rcases Nat.lt_or_ge (e + 1) D with h | h
    · obtain ⟨f, hf⟩ : ∃ f, D - e = f + 1 + 1 := ⟨D - e - 2, by omega⟩
      have h2 := ih (e + 1) (u + 1) h
      rw [show e + 1 + k = e + (k + 1) by omega, show u + 1 + k = u + (k + 1) by omega] at h2
      have hf' : D - (e + 1) = f + 1 := by omega
      refine LTM.Reach.trans ?_ h2
      unfold cT
      rw [hf, hf']
      rcases u with _ | u
      · have h1 := tStep0 _ e f k hW
        cnorm
        exact h1
      · have h1 := tStep _ e f k u hW
        cnorm
        exact h1
    · have hDe : D = e + 1 := by omega
      have h2 := ih 0 (u + 1) (by omega)
      rw [show (0 + k) % D = (e + (k + 1)) % D by rw [show e + (k + 1) = D + k by omega, Nat.add_mod_left,
        Nat.zero_add], show u + 1 + k = u + (k + 1) by omega] at h2
      refine LTM.Reach.trans ?_ h2
      unfold cT
      rw [show D - e = 0 + 1 by omega, Nat.sub_zero, hDe]
      rcases u with _ | u
      · have h1 := tReset0 _ e k hW
        cnorm
        exact h1
      · have h1 := tReset _ e k u hW
        cnorm
        exact h1

/-- One `y`-step from `D = v - u`, `Q = q`: `D' = v' - u'`, `Q' = q + b`. -/
theorem yStep (a S n b u v q : Nat) (hb : 1 ≤ b) (hS : 1 ≤ S) (huv : u = 0 ∨ v = 0) :
    (1 ≤ u - a → LL.Reach (cY a S n b u v q) (cY a S n b (u - a) 0 (q + b))) ∧
    (u - a = 0 → v + (a - u) = 0 → LL.Reach (cY a S n b u v q) (cY a S n b 0 0 (q + b))) ∧
    (b < v + (a - u) → ∃ i j, LL.Reach (cY a S n b u v q) (cfgX a S n b (q + b) i j)) ∧
    (1 ≤ v + (a - u) → v + (a - u) ≤ b → (q + b) % (v + (a - u)) = 0 →
      LL.Reach (cY a S n b u v q) (cfgG (S - 1) n)) ∧
    (1 ≤ v + (a - u) → v + (a - u) ≤ b → (q + b) % (v + (a - u)) ≠ 0 →
      LL.Reach (cY a S n b u v q) (cY a S n b 0 (v + (a - u)) (q + b))) := by
  have h0 := yAdd a S n b u v q huv
  have hT : W13 (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ 1 ::
    (List.replicate b 3 ++ 1 :: List.replicate (q + b) 3)))) := by wt
  refine ⟨fun h => ?_, fun h1 h2 => ?_, fun h => ?_, fun h1 h2 h3 => ?_, fun h1 h2 h3 => ?_⟩
  · obtain ⟨r, hr⟩ : ∃ r, u - a = r + 1 := ⟨u - a - 1, by omega⟩
    have hv : v + (a - u) = 0 := by omega
    rw [hv, hr] at h0
    rw [hr]
    have h1 := w1Neg _ r hT
    unfold cW cY Rt at *
    cnorm
    exact h0.trans h1
  · rw [h1, h2] at h0
    have h3 := w1Zero _ hT
    unfold cW cY Rt at *
    cnorm
    exact h0.trans h3
  · obtain ⟨p, hp⟩ : ∃ p, v + (a - u) = p + 1 := ⟨v + (a - u) - 1, by omega⟩
    have hu : u - a = 0 := by omega
    rw [hu, hp] at h0
    obtain ⟨i, j, h1⟩ := (cPhase a S n b p (q + b)).1 (by omega)
    exact ⟨i, j, h0.trans h1⟩
  · obtain ⟨p, hp⟩ : ∃ p, v + (a - u) = p + 1 := ⟨v + (a - u) - 1, by omega⟩
    have hu : u - a = 0 := by omega
    rw [hu, hp] at h0
    rw [hp] at h3
    have h4 := (cPhase a S n b p (q + b)).2 (by omega)
    have h5 := tLoop (p + 1) a S n b (by omega) (q + b) 0 0 (by omega)
    simp only [Nat.zero_add] at h5
    rw [h3] at h5
    obtain ⟨s, rfl⟩ : ∃ s, S = s + 1 := ⟨S - 1, by omega⟩
    obtain ⟨w, hw⟩ : ∃ w, q + b = w + 1 := ⟨q + b - 1, by omega⟩
    rw [hw] at h0 h4 h5
    have h6 := tDiv p a s n b w
    refine h0.trans (h4.trans (h5.trans ?_))
    unfold cT cfgG
    rw [Nat.add_sub_cancel]
    cnorm
    exact h6
  · obtain ⟨p, hp⟩ : ∃ p, v + (a - u) = p + 1 := ⟨v + (a - u) - 1, by omega⟩
    have hu : u - a = 0 := by omega
    rw [hu, hp] at h0
    rw [hp] at h3 ⊢
    have h4 := (cPhase a S n b p (q + b)).2 (by omega)
    have h5 := tLoop (p + 1) a S n b (by omega) (q + b) 0 0 (by omega)
    simp only [Nat.zero_add] at h5
    obtain ⟨e, he⟩ : ∃ e, (q + b) % (p + 1) = e + 1 := ⟨(q + b) % (p + 1) - 1, by omega⟩
    have hep : e + 1 < p + 1 := he ▸ Nat.mod_lt _ (by omega)
    rw [he] at h5
    obtain ⟨w, hw⟩ : ∃ w, q + b = w + 1 := ⟨q + b - 1, by omega⟩
    have h6 := tNot (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ 1 ::
      List.replicate b 3))) e (p - e) w (by wt)
    have h7 := y0Walk (3 :: (List.replicate e 3 ++ (List.replicate (p - e) 3 ++ 1 :: (List.replicate a 3 ++ 1 ::
      (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ 1 :: (List.replicate b 3 ++ 1 ::
      (List.replicate w 3 ++ [3])))))))) [] (by wt) W123.nil
    have h8 := y1Pos (List.replicate a 3 ++ 1 :: (List.replicate S 3 ++ 1 :: (List.replicate n 3 ++ 1 ::
      (List.replicate b 3 ++ 1 :: List.replicate (q + b) 3)))) (p + 1) (by wt)
    refine h0.trans (h4.trans (h5.trans ?_))
    rw [hw] at h5 h8 ⊢
    unfold cT cY Rt
    rw [show p + 1 - (e + 1) = p - e by omega]
    have hpe : List.replicate (p + 1) 3 = 3 :: (List.replicate e 3 ++ List.replicate (p - e) 3) := by
      rw [← rep_add, show e + (p - e) = p by omega, List.replicate_succ]
    rw [hpe] at h8 ⊢
    cnorm
    exact h6.trans (h7.trans h8)

/-! ## The next `x`: `a -= 4`, `b -= n`; or the halt -/

theorem xnLoop (Y : List Nat) (hY : W123 Y) : ∀ k c d e,
    LL.Reach (hd QErdosStraus.«XN2» (Y ++ 1 :: (List.replicate (c + k) 3 ++ List.replicate d 2 ++ 1 ::
        List.replicate (e + k) 3)) [1])
      (hd QErdosStraus.«XN2» (Y ++ 1 :: (List.replicate c 3 ++ List.replicate (d + k) 2 ++ 1 ::
        List.replicate e 3)) [1]) := by
  intro k
  induction k with
  | zero => intro c d e; simpa using LTM.Reach.refl LL _
  | succ k ih =>
    intro c d e
    have h1 := xnUnit Y (c + k) d (e + k) hY
    have h2 := ih c (d + 1) e
    rw [show d + 1 + k = d + (k + 1) by omega] at h2
    rw [show c + (k + 1) = c + k + 1 from rfl, show e + (k + 1) = e + k + 1 from rfl]
    cnorm
    exact h1.trans h2

theorem xPhase (a S n b q i j : Nat) (hbn : n ≤ b) :
    LL.Reach (cfgX (a + 5) S n b q i j) (cfgK (a + 1) S n (b - n)) := by
  have h1 := xNext i j a S n b q
  have h2 := xnLoop (1 :: 3 :: (List.replicate a 3 ++ 1 :: List.replicate S 3)) (by wt) n 0 0 (b - n)
  have h3 := xnDone (1 :: 3 :: (List.replicate a 3 ++ 1 :: List.replicate S 3)) n (b - n) (by wt)
  rw [Nat.sub_add_cancel hbn] at h2
  simp only [Nat.zero_add] at h2
  unfold cfgX cfgK
  cnorm
  exact h1.trans (h2.trans h3)

theorem xHalt (a S n b q i j : Nat) (h1 : 1 ≤ a) (h4 : a ≤ 4) :
    ∃ q' A R, LL.Reach (cfgX a S n b q i j) (hdR q' A (1 :: R)) ∧ (q', 1) ∈ erdosStrausHalt := by
  unfold cfgX
  rcases a with _ | _ | _ | _ | _ | a
  · omega
  · exact ⟨_, _, _, xHalt1 i j S n b q, by decide⟩
  · exact ⟨_, _, _, xHalt2 i j S n b q, by decide⟩
  · exact ⟨_, _, _, xHalt3 i j S n b q, by decide⟩
  · exact ⟨_, _, _, xHalt4 i j S n b q, by decide⟩
  · omega

/-! ## The search for `y`, then for `x` -/

/-- `y` solves `a y z = b (y + z)`: `0 < D ≤ b` and `D ∣ b y`, `D = a y - b`. -/
def Good (a b y : Nat) : Prop := b < a * y ∧ a * y - b ≤ b ∧ (b * y) % (a * y - b) = 0

/-- The start of the `y + 1`-st `y`-step. -/
def cYy (a S n b y : Nat) : ZC := cY a S n b (b - a * y) (a * y - b) (b * y)

theorem cY_congr (a S n b : Nat) {u v q u' v' q' : Nat} (h1 : u = u') (h2 : v = v') (h3 : q = q') :
    cY a S n b u v q = cY a S n b u' v' q' := by subst h1 h2 h3; rfl

theorem cYy0 (a S n b : Nat) : cYy a S n b 0 = cY a S n b b 0 0 :=
  cY_congr a S n b (by rw [Nat.mul_zero, Nat.sub_zero]) (by rw [Nat.mul_zero, Nat.zero_sub])
    (by rw [Nat.mul_zero])

theorem yLoop (a S n b : Nat) (hb : 1 ≤ b) (hS : 1 ≤ S) : ∀ f y, a * y ≤ b + b → b + b < a * (y + f) →
    ((∃ y', y < y' ∧ Good a b y') → LL.Reach (cYy a S n b y) (cfgG (S - 1) n)) ∧
    ((¬ ∃ y', y < y' ∧ Good a b y') → ∃ q i j, LL.Reach (cYy a S n b y) (cfgX a S n b q i j)) := by
  intro f
  induction f with
  | zero => intro y h1 h2; rw [Nat.add_zero] at h2; omega
  | succ f ih =>
    intro y h1 h2
    have hA : a * (y + 1) = a * y + a := Nat.mul_succ a y
    have hB : b * (y + 1) = b * y + b := Nat.mul_succ b y
    obtain ⟨s1, s2, s3, s4, s5⟩ := yStep a S n b (b - a * y) (a * y - b) (b * y) hb hS (by omega)
    have hv : a * y - b + (a - (b - a * y)) = a * (y + 1) - b := by omega
    rw [hv] at s3 s4 s5
    -- the next `y` is no solution, and the search goes on from it
    have go : ¬ Good a b (y + 1) → a * (y + 1) ≤ b + b → LL.Reach (cYy a S n b y) (cYy a S n b (y + 1)) →
        ((∃ y', y < y' ∧ Good a b y') → LL.Reach (cYy a S n b y) (cfgG (S - 1) n)) ∧
        ((¬ ∃ y', y < y' ∧ Good a b y') → ∃ q i j, LL.Reach (cYy a S n b y) (cfgX a S n b q i j)) := by
      intro hg hle hr
      have ⟨i1, i2⟩ := ih (y + 1) hle (by rw [show y + 1 + f = y + (f + 1) by omega]; exact h2)
      have ex : (∃ y', y < y' ∧ Good a b y') ↔ ∃ y', y + 1 < y' ∧ Good a b y' := by
        constructor
        · rintro ⟨y', h, g⟩
          refine ⟨y', ?_, g⟩
          rcases Nat.lt_or_eq_of_le (Nat.succ_le_of_lt h) with h' | h'
          · exact h'
          · subst h'; exact absurd g hg
        · rintro ⟨y', h, g⟩; exact ⟨y', by omega, g⟩
      rw [ex]
      exact ⟨fun h => hr.trans (i1 h), fun h => let ⟨q, i, j, r⟩ := i2 h; ⟨q, i, j, hr.trans r⟩⟩
    rcases Nat.lt_or_ge (a * (y + 1)) b with hlt | hge
    · refine go (fun g => by unfold Good at g; omega) (by omega) ?_
      have := s1 (by omega)
      unfold cYy
      rwa [cY_congr a S n b (show b - a * y - a = b - a * (y + 1) by omega)
        (show 0 = a * (y + 1) - b by omega) (show b * y + b = b * (y + 1) by omega)] at this
    rcases Nat.lt_or_ge b (a * (y + 1)) with hgt | hle
    · rcases Nat.lt_or_ge (b + b) (a * (y + 1)) with hbig | hsm
      · obtain ⟨i, j, r⟩ := s3 (by omega)
        refine ⟨fun ⟨y', h, g⟩ => ?_, fun _ => ⟨_, i, j, r⟩⟩
        have : a * (y + 1) ≤ a * y' := Nat.mul_le_mul_left a h
        unfold Good at g; omega
      · by_cases hm : (b * y + b) % (a * (y + 1) - b) = 0
        · have r := s4 (by omega) (by omega) hm
          refine ⟨fun _ => r, fun hn => absurd ⟨y + 1, by omega, ?_⟩ hn⟩
          exact ⟨hgt, by omega, by rw [hB]; exact hm⟩
        · refine go (fun g => hm (by rw [← hB]; exact g.2.2)) hsm ?_
          have := s5 (by omega) (by omega) hm
          unfold cYy
          rwa [cY_congr a S n b (show 0 = b - a * (y + 1) by omega) rfl
            (show b * y + b = b * (y + 1) by omega)] at this
    · refine go (fun g => by unfold Good at g; omega) (by omega) ?_
      have := s2 (by omega) (by omega)
      unfold cYy
      rwa [cY_congr a S n b (show 0 = b - a * (y + 1) by omega) (show 0 = a * (y + 1) - b by omega)
        (show b * y + b = b * (y + 1) by omega)] at this

/-- Some `x' ≤ x` (with `a = 4 x' - m ≥ 1`) has a `y`. -/
def SolX (m x : Nat) : Prop := ∃ x' ≤ x, m < 4 * x' ∧ ∃ y, Good (4 * x' - m) (m * x') y

theorem xLoop (m : Nat) (hm : 1 ≤ m) : ∀ x, m < 4 * x →
    (SolX m x → LL.Reach (cfgK (4 * x - m) (m * m) m (m * x)) (cfgG (m * m - 1) m)) ∧
    (¬ SolX m x → ∃ q' A R, LL.Reach (cfgK (4 * x - m) (m * m) m (m * x)) (hdR q' A (1 :: R)) ∧
      (q', 1) ∈ erdosStrausHalt) := by
  have hS : 1 ≤ m * m := Nat.mul_pos hm hm
  intro x
  induction x with
  | zero => intro h; omega
  | succ x ih =>
    intro hx
    have hb : 1 ≤ m * (x + 1) := Nat.mul_pos hm (Nat.succ_pos x)
    have hk := kPhase (4 * (x + 1) - m) (m * m) m (m * (x + 1))
    rw [← cYy0] at hk
    have hf : m * (x + 1) + m * (x + 1) < (4 * (x + 1) - m) * (2 * (m * (x + 1)) + 1) := by
      have := Nat.le_mul_of_pos_left (2 * (m * (x + 1)) + 1) (show 0 < 4 * (x + 1) - m by omega)
      omega
    have ⟨y1, y2⟩ := yLoop (4 * (x + 1) - m) (m * m) m (m * (x + 1)) hb hS _ 0
      (by rw [Nat.mul_zero]; omega) (by rw [Nat.zero_add]; exact hf)
    have ey : (∃ y', 0 < y' ∧ Good (4 * (x + 1) - m) (m * (x + 1)) y') ↔
        ∃ y, Good (4 * (x + 1) - m) (m * (x + 1)) y :=
      ⟨fun ⟨y, _, g⟩ => ⟨y, g⟩, fun ⟨y, g⟩ => ⟨y, Nat.pos_of_ne_zero fun h => by
        subst h; unfold Good at g; rw [Nat.mul_zero] at g; omega, g⟩⟩
    rw [ey] at y1 y2
    have es : SolX m (x + 1) ↔ (∃ y, Good (4 * (x + 1) - m) (m * (x + 1)) y) ∨ SolX m x := by
      constructor
      · rintro ⟨x', hx', h1, h2⟩
        rcases Nat.lt_or_eq_of_le hx' with h | h
        · exact Or.inr ⟨x', by omega, h1, h2⟩
        · subst h; exact Or.inl h2
      · rintro (h | ⟨x', hx', h1, h2⟩)
        · exact ⟨x + 1, Nat.le_refl _, hx, h⟩
        · exact ⟨x', by omega, h1, h2⟩
    rw [es]
    by_cases hy : ∃ y, Good (4 * (x + 1) - m) (m * (x + 1)) y
    · exact ⟨fun _ => hk.trans (y1 hy), fun h => absurd (Or.inl hy) h⟩
    obtain ⟨q, i, j, r⟩ := y2 hy
    rcases Nat.lt_or_ge (4 * (x + 1) - m) 5 with h4 | h5
    · obtain ⟨q', A, R, r', hh⟩ := xHalt (4 * (x + 1) - m) (m * m) m (m * (x + 1)) q i j (by omega) (by omega)
      refine ⟨fun h => ?_, fun _ => ⟨q', A, R, hk.trans (r.trans r'), hh⟩⟩
      rcases h with h | ⟨x', hx', h1, -⟩
      · exact absurd h hy
      · omega
    · have hmx : m * (x + 1) = m * x + m := Nat.mul_succ m x
      have hx' := xPhase (4 * (x + 1) - m - 5) (m * m) m (m * (x + 1)) q i j (by omega)
      rw [show 4 * (x + 1) - m - 5 + 5 = 4 * (x + 1) - m by omega,
        show 4 * (x + 1) - m - 5 + 1 = 4 * x - m by omega, show m * (x + 1) - m = m * x by omega] at hx'
      have ⟨i1, i2⟩ := ih (by omega)
      have r0 := hk.trans (r.trans hx')
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases h with h | h
        · exact absurd h hy
        · exact r0.trans (i1 h)
      · obtain ⟨q', A, R, r', hh⟩ := i2 fun h' => h (Or.inr h')
        exact ⟨q', A, R, r0.trans r', hh⟩

/-! ## The arithmetic -/

/-- `4 / m = 1 / x + 1 / y + 1 / z` has a solution. -/
def Sol (m : Nat) : Prop := ∃ x y z, 0 < x ∧ 0 < y ∧ 0 < z ∧ 4 * x * y * z = m * (y * z + x * z + x * y)

theorem sol_sorted (m x y z : Nat) (hm : 2 ≤ m) (hx : 0 < x) (hy : 0 < y) (hxy : x ≤ y) (hyz : y ≤ z)
    (h : 4 * x * y * z = m * (y * z + x * z + x * y)) : SolX m m := by
  have hz : 0 < z := by omega
  have hyz0 : 0 < y * z := Nat.mul_pos hy hz
  -- `m < 4 x`
  have h1 : m < 4 * x := by
    have : m * (y * z) < 4 * x * (y * z) := by
      have : 0 < m * (x * z + x * y) := Nat.mul_pos (by omega) (Nat.add_pos_left (Nat.mul_pos hx hz) _)
      grind
    exact Nat.lt_of_mul_lt_mul_right this
  -- `x ≤ m`
  have h2 : x ≤ m := by
    have e1 : x * z ≤ y * z := Nat.mul_le_mul_right z hxy
    have e2 : x * y ≤ y * z := by rw [Nat.mul_comm y z]; exact Nat.mul_le_mul_right y (by omega)
    have : 4 * x * (y * z) ≤ 3 * m * (y * z) := by
      have := Nat.mul_le_mul_left m (show y * z + x * z + x * y ≤ 3 * (y * z) by omega)
      grind
    have := Nat.le_of_mul_le_mul_right this hyz0
    omega
  refine ⟨x, h2, h1, y, ?_⟩
  generalize ha : 4 * x - m = a
  generalize hb : m * x = b
  have hab : a * y * z = b * y + b * z := by
    have : a + m = 4 * x := by omega
    grind
  have hb0 : 0 < b := by rw [← hb]; exact Nat.mul_pos (by omega) hx
  -- `b < a y`
  have g1 : b < a * y := by
    have : b * z < a * y * z := by
      have := Nat.mul_pos hb0 hy
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hD : (a * y - b) * z = b * y := by
    rw [Nat.sub_mul]; omega
  refine ⟨g1, ?_, ?_⟩
  · have : (a * y - b) * z ≤ b * z := by rw [hD]; exact Nat.mul_le_mul_left b hyz
    exact Nat.le_of_mul_le_mul_right this hz
  · rw [← hD]; exact Nat.mul_mod_right _ _

theorem sol_iff (m : Nat) (hm : 2 ≤ m) : Sol m ↔ SolX m m := by
  constructor
  · rintro ⟨x, y, z, hx, hy, hz, h⟩
    rcases Nat.le_total x y with hxy | hxy <;> rcases Nat.le_total y z with hyz | hyz <;>
      rcases Nat.le_total x z with hxz | hxz
    all_goals first
      | exact sol_sorted m x y z hm hx hy hxy hyz h
      | exact sol_sorted m x z y hm hx hz hxz hyz (by grind)
      | exact sol_sorted m y x z hm hy hx hxy hxz (by grind)
      | exact sol_sorted m y z x hm hy hz hyz hxz (by grind)
      | exact sol_sorted m z x y hm hz hx hxz hxy (by grind)
      | exact sol_sorted m z y x hm hz hy hyz hxy (by grind)
  · rintro ⟨x, -, hx, y, g1, -, g3⟩
    generalize ha : 4 * x - m = a at g1 g3
    generalize hb : m * x = b at g1 g3
    obtain ⟨z, hz⟩ := Nat.dvd_of_mod_eq_zero g3
    have hb0 : 0 < b := by rw [← hb]; exact Nat.mul_pos (by omega) (by omega)
    have hy : 0 < y := Nat.pos_of_ne_zero fun h => by subst h; rw [Nat.mul_zero] at g1; omega
    refine ⟨x, y, z, by omega, hy, Nat.pos_of_ne_zero fun h => ?_, ?_⟩
    · subst h; rw [Nat.mul_zero] at hz; exact Nat.ne_of_gt (Nat.mul_pos hb0 hy) hz
    · rw [Nat.sub_mul] at hz
      have : b * z ≤ a * y * z := Nat.mul_le_mul_right z (Nat.le_of_lt g1)
      have hab : a * y * z = b * y + b * z := by omega
      have : a + m = 4 * x := by omega
      grind

/-! ## The run -/

/-- At `n = m`, after `x = m + 1, …` -/
def cfgG' (m : Nat) : ZC := cfgG (m * m - 1) m

theorem init' : LL.Reach ⟨0, blank, blank⟩ (cfgG' 1) := init

/-- One `n`, without a solution: on to `n + 1`. -/
theorem runN (m : Nat) (hm : 1 ≤ m) (h : SolX (m + 1) (m + 1)) : Reach1 (cfgG' m) (cfgG' (m + 1)) := by
  have h1 := nStep (m * m - 1) m
  have h2 := (xLoop (m + 1) (by omega) (m + 1) (by omega)).1 h
  have e : m * m - 1 + 2 * m + 2 = (m + 1) * (m + 1) := by
    have : 1 ≤ m * m := Nat.mul_pos hm hm
    rw [show (m + 1) * (m + 1) = m * m + 2 * m + 1 by grind]; omega
  rw [e, show 3 * (m + 1) = 4 * (m + 1) - (m + 1) by omega] at h1
  obtain ⟨k, hk, e1⟩ := h1
  obtain ⟨k', e2⟩ := h2
  unfold cfgG'
  exact ⟨k + k', by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

theorem haltN (m : Nat) (hm : 1 ≤ m) (h : ¬ SolX (m + 1) (m + 1)) :
    ∃ q' A R, LL.Reach (cfgG' m) (hdR q' A (1 :: R)) ∧ (q', 1) ∈ erdosStrausHalt := by
  obtain ⟨k, -, e1⟩ := nStep (m * m - 1) m
  obtain ⟨q', A, R, ⟨k', e2⟩, hh⟩ := (xLoop (m + 1) (by omega) (m + 1) (by omega)).2 h
  have e : m * m - 1 + 2 * m + 2 = (m + 1) * (m + 1) := by
    have : 1 ≤ m * m := Nat.mul_pos hm hm
    rw [show (m + 1) * (m + 1) = m * m + 2 * m + 1 by grind]; omega
  rw [e, show 3 * (m + 1) = 4 * (m + 1) - (m + 1) by omega] at e1
  unfold cfgG'
  exact ⟨q', A, R, ⟨k + k', by rw [LTM.zrun_add, e1]; exact e2⟩, hh⟩

/-- With solutions for `2, …, n + 1`, the machine reaches `n + 1`. -/
theorem reachN : ∀ n, (∀ n' < n, SolX (n' + 2) (n' + 2)) → ∃ t, n ≤ t ∧ LL.zconf t = some (cfgG' (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨m, hm⟩ := init'
    exact ⟨0 + m, Nat.zero_le _, (zconf_add LL 0 m rfl hm).1⟩
  | succ n ih =>
    intro hns
    obtain ⟨t, ht, h⟩ := ih fun n' hn' => hns n' (by omega)
    obtain ⟨m, hm, e⟩ := runN (n + 1) (by omega) (hns n (by omega))
    exact ⟨t + m, by omega, (zconf_add LL t m h e).1⟩

theorem hdR_R0 (q : Nat) (A X : List Nat) : (hdR q A (1 :: X)).R 0 = 1 := rfl

theorem haltAt (n : Nat) (h : ¬ SolX (n + 2) (n + 2)) (hns : ∀ n' < n, SolX (n' + 2) (n' + 2)) :
    ∃ k c, erdosStrausLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ erdosStrausHalt := by
  obtain ⟨t, -, h0⟩ := reachN n hns
  obtain ⟨q', A, R, ⟨m, hm⟩, hh⟩ := haltN (n + 1) (by omega) h
  obtain ⟨c', hc, hrel⟩ := zconf_rel LL (t + m) _ (zconf_add LL t m h0 hm).1
  refine ⟨t + m, c', hc, ?_⟩
  have h1 : c'.q = q' := by rw [hrel.q]; rfl
  have h2 : c'.tape c'.head = 1 := by
    have := hrel.R 0
    simp at this
    rw [this]
    exact hdR_R0 _ A R
  rw [h1, h2]
  exact hh

theorem haltOf : ∀ n, (∃ r ≤ n, ¬ SolX (r + 2) (r + 2)) →
    ∃ k c, erdosStrausLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ erdosStrausHalt := by
  intro n
  induction n with
  | zero =>
    rintro ⟨r, hr, h⟩
    obtain rfl : r = 0 := by omega
    exact haltAt 0 h fun r' h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro ⟨r, hr, h⟩
    by_cases h' : ∃ r' ≤ n, ¬ SolX (r' + 2) (r' + 2)
    · exact ih h'
    · have hr' : r = n + 1 := Nat.le_antisymm hr (Nat.not_lt.1 fun hlt => h' ⟨r, by omega, h⟩)
      subst hr'
      exact haltAt (n + 1) h fun r' hr' => Classical.byContradiction fun hc => h' ⟨r', by omega, hc⟩

end ZP.ES

/-- The Erdős–Straus machine halts iff some `n ≥ 2` has no `4 / n = 1 / x + 1 / y + 1 / z`. -/
theorem ZC.erdosStrausHalts_iff : ZC.Halts ZC.erdosStrausMachine ↔ ¬ ZC.ErdosStraus := by
  refine ZP.erdosStraus_halts_iff ZC.ErdosStraus (fun hE k => ?_) (fun hE => ?_)
  · obtain ⟨k', hk, h⟩ := ZP.ES.reachN k fun n _ =>
      (ZP.ES.sol_iff (n + 2) (by omega)).1 (hE (n + 2) (by omega))
    obtain ⟨y, hy⟩ := ZP.Cry.zconf_pre' _ k (k' - k) _ (by rw [Nat.add_sub_cancel' hk]; exact h)
    obtain ⟨c, hc, -⟩ := ZP.zconf_rel _ k y hy
    exact ⟨c, hc⟩
  · have : ∃ r, ¬ ZP.ES.SolX (r + 2) (r + 2) := Classical.byContradiction fun h =>
      hE fun n hn => (ZP.ES.sol_iff n hn).2 (by
        have := Classical.not_not.1 (not_exists.1 h (n - 2))
        rwa [Nat.sub_add_cancel hn] at this)
    obtain ⟨r, h⟩ := this
    exact ZP.ES.haltOf r ⟨r, Nat.le_refl _, h⟩
