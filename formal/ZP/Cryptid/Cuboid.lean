module

public import ZP.Cryptid.CuboidSeg
public import ZP.Cryptid.CertCuboid

@[expose] public section

/-!
# The perfect-cuboid machine halts iff a perfect cuboid exists

`cuboidLogic` (`cryptids/cuboid.py`) keeps `S W0 a W1 b W2 c W3 T W4 O W5` =
`1^s M 1^a M 1^b M 1^c M 1^t M 1^o M`. For each composition `a + b + c = N`, `N = 3, 4, …`, it runs
the steps `T = 1, …, 13` = `A B Q  A C Q  B C Q  A B C Q`: `X` adds `x²` to `S` (per unit of `x`, the
odd number `O` is appended to `S`, then `O += 2`), `Q` subtracts `1, 3, 5, …` from `S` and goes on iff
`S` runs out exactly at the end of a round. `T = 14` is the specified halt. The segments are
`ZP/Cryptid/CuboidSeg.lean` (`formal/scripts/gen_cuboid.py`).
-/

namespace ZP.Cub

open ZP.Cry

/-- List normal form. -/
macro "cnorm" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
  List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm] at *)

macro "wt" : tactic => `(tactic| repeat (first
  | exact W123.nil | exact W13.nil | assumption | exact W13.w ‹_› | exact W123.rep (by decide)
  | exact W13.rep (by decide) | refine W13.app ?_ ?_ | refine W123.app ?_ ?_
  | refine W13.cons (by decide) ?_ | refine W123.cons (by decide) ?_))

/-! ## Squaring: `S += x²` -/

/-- `O` units appended to `S`, one by one. -/
theorem sqSteps (Pm Y : List Nat) (hPm : W123 Pm) (hY : W13 Y) : ∀ u s v,
    LL.Reach (hd QCuboid.«CS» (List.replicate s 3 ++ Pm ++ 2 :: Y ++ 1 :: (List.replicate u 3 ++ List.replicate v 2)) [1])
      (hd QCuboid.«CS» (List.replicate (s + u) 3 ++ Pm ++ 2 :: Y ++ 1 :: List.replicate (u + v) 2) [1]) := by
  intro u
  induction u with
  | zero => intro s v; simpa using LTM.Reach.refl LL _
  | succ u ih =>
    intro s v
    have h1 := sqStep Pm Y s u v hPm hY
    have h2 := ih (s + 1) (v + 1)
    rw [show s + 1 + u = s + (u + 1) by omega, show u + (v + 1) = u + 1 + v by omega] at h2
    cnorm
    exact h1.trans h2

/-- The sum `o + (o + 2) + …` of `j` odd numbers from `o`. -/
def oddSum : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, o => o + oddSum j (o + 2)

theorem oddSum_eq : ∀ j o, oddSum j o + j = j * (o + j) := by
  intro j
  induction j with
  | zero => intro o; simp [oddSum]
  | succ j ih =>
    intro o
    have := ih (o + 2)
    simp only [oddSum, Nat.succ_mul, Nat.mul_add] at this ⊢
    omega

/-- The units of `x` one by one: unit `i` appends `O = 2 i + 1` to `S`. -/
theorem xLoop (P R2 : List Nat) (hP : W13 P) (hR2 : W13 R2) : ∀ j i s o,
    LL.Reach (hdR QCuboid.«MK» (List.replicate s 3 ++ P ++ 1 :: List.replicate i 2)
        (List.replicate j 3 ++ 1 :: R2 ++ 1 :: 3 :: List.replicate o 3 ++ [1]))
      (hdR QCuboid.«MK» (List.replicate (s + oddSum j (o + 1)) 3 ++ P ++ 1 :: List.replicate (i + j) 2)
        (1 :: R2 ++ 1 :: 3 :: List.replicate (o + 2 * j) 3 ++ [1])) := by
  intro j
  induction j with
  | zero => intro i s o; simpa [oddSum] using LTM.Reach.refl LL _
  | succ j ih =>
    intro i s o
    have h1 := mkU P R2 s i j o hP hR2
    have h2 := sqSteps (P ++ 1 :: List.replicate i 2) (List.replicate j 3 ++ 1 :: R2) (by wt) (by wt)
      (o + 1) s 0
    have h3 := sqEnd (P ++ 1 :: List.replicate i 2) (List.replicate j 3 ++ 1 :: R2) (s + (o + 1)) (o + 1 + 0)
      (by wt) (by wt)
    have h4 := ih (i + 1) (s + (o + 1)) (o + 2)
    rw [show s + (o + 1) + oddSum j (o + 2 + 1) = s + oddSum (j + 1) (o + 1) by
        rw [show o + 2 + 1 = o + 1 + 2 by omega]; simp only [oddSum]; omega,
      show i + 1 + j = i + (j + 1) by omega, show o + 2 + 2 * j = o + 2 * (j + 1) by omega] at h4
    cnorm
    exact ((h1.trans h2).trans h3).trans h4

/-- A whole `X` step from its first unit: `S += x²`, `T += 1`, `O := 1`, back to the count. -/
theorem xPhase (P R2 : List Nat) (hP : W13 P) (hR2 : W13 R2) (s x : Nat) :
    LL.Reach (hdR QCuboid.«MK» (List.replicate s 3 ++ P ++ [1]) (List.replicate (x + 1) 3 ++ 1 :: R2 ++ [1, 3, 1]))
      (hd QCuboid.«C0» (List.replicate (s + (x + 1) * (x + 1)) 3 ++ P ++ 1 :: List.replicate (x + 1) 3 ++ 1 :: R2 ++ [3])
        [1, 3, 1]) := by
  have h1 := xLoop P R2 hP hR2 (x + 1) 0 s 0
  have h2 := mkEnd P R2 (s + oddSum (x + 1) (0 + 1)) (0 + (x + 1)) (2 * x) hP hR2
  have e := oddSum_eq (x + 1) 1
  rw [show s + oddSum (x + 1) (0 + 1) = s + (x + 1) * (x + 1) by
    simp only [Nat.zero_add]; simp only [Nat.succ_mul, Nat.mul_add] at e ⊢; omega] at h1 h2
  rw [show 0 + 2 * (x + 1) = 2 * x + 1 + 1 by omega, Nat.zero_add] at h1
  rw [Nat.zero_add] at h2
  cnorm
  exact h1.trans h2

/-! ## The square test -/

/-- `u` units of `O` taken from `S`, one by one. -/
theorem qSteps (Q : List Nat) (hQ : W13 Q) : ∀ u s w v,
    LL.Reach (hd QCuboid.«CS» (List.replicate (s + u) 3 ++ 1 :: Q ++ 1 :: (List.replicate (w + u) 3 ++ List.replicate v 2)) [1])
      (hd QCuboid.«CS» (List.replicate s 3 ++ 1 :: Q ++ 1 :: (List.replicate w 3 ++ List.replicate (u + v) 2)) [1]) := by
  intro u
  induction u with
  | zero => intro s w v; simpa using LTM.Reach.refl LL _
  | succ u ih =>
    intro s w v
    have h1 := qStep Q (s + u) (w + u) v hQ
    have h2 := ih s w (v + 1)
    rw [show u + (v + 1) = u + 1 + v by omega] at h2
    rw [show s + (u + 1) = s + u + 1 by omega, show w + (u + 1) = w + u + 1 by omega]
    cnorm
    exact h1.trans h2

theorem sq_succ (r : Nat) : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by
  simp only [Nat.succ_mul, Nat.mul_succ]; omega

theorem not_sq {r n : Nat} (h1 : r * r < n) (h2 : n < r * r + 2 * r + 1) : ¬ ZC.IsSquare n := by
  rintro ⟨k, rfl⟩
  rcases Nat.lt_or_ge r k with h | h
  · have : (r + 1) * (r + 1) ≤ k * k := Nat.mul_le_mul h h
    rw [sq_succ] at this; omega
  · have : k * k ≤ r * r := Nat.mul_le_mul h h
    omega

/-- The rounds of the square test, round `r` (`O = 2 r + 1`) with `S = m`: a square `r² + m` ends with
`T += 1`, a non-square in the state `F`. -/
theorem qGo (Q : List Nat) (hQ : W13 Q) (F : ZC)
    (hF : ∀ u v, LL.Reach (hd QCuboid.«CS» (1 :: Q ++ 1 :: (List.replicate (u + 1) 3 ++ List.replicate v 2)) [1]) F) :
    ∀ m r, 0 < m →
      (ZC.IsSquare (r * r + m) →
        LL.Reach (hd QCuboid.«CS» (List.replicate m 3 ++ 1 :: Q ++ 1 :: List.replicate (2 * r + 1) 3) [1])
          (hd QCuboid.«C0» (1 :: Q ++ [3]) [1, 3, 1])) ∧
      (¬ ZC.IsSquare (r * r + m) →
        LL.Reach (hd QCuboid.«CS» (List.replicate m 3 ++ 1 :: Q ++ 1 :: List.replicate (2 * r + 1) 3) [1]) F) := by
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
  intro r hm
  rcases Nat.lt_or_ge m (2 * r + 1) with hlt | hge
  · -- `S` runs out inside the round: not a square
    have hns : ¬ ZC.IsSquare (r * r + m) :=
      not_sq (r := r) (by omega) (by omega)
    refine ⟨fun h => absurd h hns, fun _ => ?_⟩
    have h1 := qSteps Q hQ m 0 (2 * r + 1 - m) 0
    rw [show 0 + m = m by omega, show 2 * r + 1 - m + m = 2 * r + 1 by omega] at h1
    obtain ⟨u, hu⟩ : ∃ u, 2 * r + 1 - m = u + 1 := ⟨2 * r - m, by omega⟩
    have h2 := hF u (m + 0)
    rw [hu] at h1
    cnorm
    exact h1.trans h2
  · have h1 := qSteps Q hQ (2 * r + 1) (m - (2 * r + 1)) 0 0
    rw [show m - (2 * r + 1) + (2 * r + 1) = m by omega] at h1
    simp only [Nat.zero_add, Nat.add_zero] at h1
    rcases Nat.lt_or_ge (2 * r + 1) m with hgt | heq
    · -- the next round
      have h2 := qEndGo Q (m - (2 * r + 1) - 1) (2 * r + 1) hQ
      obtain ⟨ih1, ih2⟩ := ih (m - (2 * r + 1)) (by omega) (r + 1) (by omega)
      have e : (r + 1) * (r + 1) + (m - (2 * r + 1)) = r * r + m := by rw [sq_succ]; omega
      rw [e] at ih1 ih2
      have e2 : m - (2 * r + 1) = m - (2 * r + 1) - 1 + 1 := by omega
      rw [e2] at h1 ih1 ih2
      rw [show 2 * (r + 1) + 1 = 2 * r + 1 + 1 + 1 by omega] at ih1 ih2
      cnorm
      exact ⟨fun h => (h1.trans h2).trans (ih1 h), fun h => (h1.trans h2).trans (ih2 h)⟩
    · -- `S` runs out exactly: a square
      have hs : ZC.IsSquare (r * r + m) := ⟨r + 1, by rw [sq_succ]; omega⟩
      refine ⟨fun _ => ?_, fun h => absurd hs h⟩
      have h2 := qEndSq Q (2 * r) hQ
      rw [show m - (2 * r + 1) = 0 by omega] at h1
      cnorm
      exact h1.trans h2

/-! ## The steps of one composition -/

/-- `S a b c T`: the tape from the left end of `S` to the last unit of `T`. -/
def E (s a b c t : Nat) : List Nat :=
  List.replicate s 3 ++ 1 :: (List.replicate a 3 ++ 1 :: (List.replicate b 3 ++ 1 ::
    (List.replicate c 3 ++ 1 :: List.replicate t 3)))

/-- The count of `T` begins (`O = 1`). -/
def cfg (s a b c t : Nat) : ZC := hd QCuboid.«C0» (E s a b c t) [1, 3, 1]

theorem xA (s a b c t : Nat) :
    LL.Reach (hdR QCuboid.«MK» (List.replicate s 3 ++ [1]) (List.replicate (a + 1) 3 ++ 1 ::
        (List.replicate b 3 ++ 1 :: (List.replicate c 3 ++ 1 :: (List.replicate t 3 ++ [1, 3, 1])))))
      (cfg (s + (a + 1) * (a + 1)) (a + 1) b c (t + 1)) := by
  have h := xPhase [] (List.replicate b 3 ++ 1 :: (List.replicate c 3 ++ 1 :: List.replicate t 3)) W13.nil
    (by wt) s a
  unfold cfg E
  cnorm
  exact h

theorem xB (s a b c t : Nat) :
    LL.Reach (hdR QCuboid.«MK» (List.replicate s 3 ++ 1 :: (List.replicate a 3 ++ [1])) (List.replicate (b + 1) 3 ++ 1 ::
        (List.replicate c 3 ++ 1 :: (List.replicate t 3 ++ [1, 3, 1]))))
      (cfg (s + (b + 1) * (b + 1)) a (b + 1) c (t + 1)) := by
  have h := xPhase (1 :: List.replicate a 3) (List.replicate c 3 ++ 1 :: List.replicate t 3) (by wt) (by wt) s b
  unfold cfg E
  cnorm
  exact h

theorem xC (s a b c t : Nat) :
    LL.Reach (hdR QCuboid.«MK» (List.replicate s 3 ++ 1 :: (List.replicate a 3 ++ 1 :: (List.replicate b 3 ++ [1])))
        (List.replicate (c + 1) 3 ++ 1 :: (List.replicate t 3 ++ [1, 3, 1])))
      (cfg (s + (c + 1) * (c + 1)) a b (c + 1) (t + 1)) := by
  have h := xPhase (1 :: List.replicate a 3 ++ 1 :: List.replicate b 3) (List.replicate t 3) (by wt) (by wt) s c
  unfold cfg E
  cnorm
  exact h

/-- A square test at `T = t` on `S = n`. -/
theorem stepQ (a b c t n : Nat) (hn : 0 < n) (F : ZC)
    (hcnt : LL.Reach (cfg n a b c t) (hd QCuboid.«CS» (List.replicate n 3 ++ 1 :: (List.replicate a 3 ++ 1 ::
      (List.replicate b 3 ++ 1 :: (List.replicate c 3 ++ 1 :: (List.replicate t 3 ++ [1, 3]))))) [1]))
    (hF : ∀ u v, LL.Reach (hd QCuboid.«CS» (1 :: (List.replicate a 3 ++ 1 :: (List.replicate b 3 ++ 1 ::
      (List.replicate c 3 ++ 1 :: (List.replicate t 3 ++ 1 :: (List.replicate (u + 1) 3 ++ List.replicate v 2)))))) [1]) F) :
    (ZC.IsSquare n → LL.Reach (cfg n a b c t) (cfg 0 a b c (t + 1))) ∧
      (¬ ZC.IsSquare n → LL.Reach (cfg n a b c t) F) := by
  have hQ : W13 (List.replicate a 3 ++ 1 :: (List.replicate b 3 ++ 1 :: (List.replicate c 3 ++ 1 :: List.replicate t 3))) := by
    wt
  obtain ⟨h1, h2⟩ := qGo _ hQ F (fun u v => by have := hF u v; cnorm; exact this) n 0 hn
  simp only [Nat.zero_add, Nat.mul_zero] at h1 h2
  refine ⟨fun h => hcnt.trans ?_, fun h => hcnt.trans ?_⟩
  · have := h1 h
    unfold cfg E
    cnorm
    exact this
  · have := h2 h
    cnorm
    exact this

/-! ## The next composition -/

def nxt : Nat × Nat × Nat → Nat × Nat × Nat
  | (a, b, c + 2) => (a, b + 1, c + 1)
  | (a, b + 2, _) => (a + 1, 1, b + 1)
  | (a, _, _) => (1, 1, a + 1)

/-- The first count of a composition. -/
def cfgT (x : Nat × Nat × Nat) : ZC := cfg 0 x.1 x.2.1 x.2.2 1

/-- A failed square test at `T = t` moves to the next composition. -/
theorem nxGo (t : Nat)
    (hC : ∀ a b c u v, LL.Reach (hd QCuboid.«CS» (1 :: (List.replicate a 3 ++ 1 :: (List.replicate b 3 ++ 1 :: 3 :: 3 ::
      (List.replicate c 3 ++ 1 :: (List.replicate t 3 ++ 1 :: 3 :: (List.replicate u 3 ++ List.replicate v 2)))))) [1])
      (hd QCuboid.«C0» (1 :: (List.replicate a 3 ++ 1 :: (List.replicate b 3 ++ 3 :: 1 :: 3 :: (List.replicate c 3 ++ [1, 3]))))
        [1, 3, 1]))
    (hB : ∀ a b u v, LL.Reach (hd QCuboid.«CS» (1 :: (List.replicate a 3 ++ 1 :: 3 :: 3 :: (List.replicate b 3 ++ 1 :: 3 ::
      1 :: (List.replicate t 3 ++ 1 :: 3 :: (List.replicate u 3 ++ List.replicate v 2))))) [1])
      (hd QCuboid.«C0» (1 :: (List.replicate a 3 ++ 3 :: 1 :: 3 :: 1 :: 3 :: (List.replicate b 3 ++ [1, 3]))) [1, 3, 1]))
    (hA : ∀ a v, LL.Reach (hd QCuboid.«CS» (1 :: (List.replicate a 3 ++ 1 :: 3 :: 1 :: 3 :: 1 ::
      (List.replicate t 3 ++ 1 :: 3 :: List.replicate v 2))) [1])
      (hd QCuboid.«C0» (1 :: 3 :: 1 :: 3 :: 1 :: (List.replicate a 3 ++ [3, 1, 3])) [1, 3, 1]))
    (hA' : ∀ a u v, LL.Reach (hd QCuboid.«CS» (1 :: (List.replicate a 3 ++ 1 :: 3 :: 1 :: 3 :: 1 ::
      (List.replicate t 3 ++ 1 :: 3 :: 3 :: (List.replicate u 3 ++ List.replicate v 2)))) [1])
      (hd QCuboid.«C0» (1 :: 3 :: 1 :: 3 :: 1 :: (List.replicate a 3 ++ [3, 1, 3])) [1, 3, 1])) :
    ∀ a b c u v, 0 < b → 0 < c →
      LL.Reach (hd QCuboid.«CS» (1 :: (List.replicate a 3 ++ 1 :: (List.replicate b 3 ++ 1 :: (List.replicate c 3 ++ 1 ::
        (List.replicate t 3 ++ 1 :: (List.replicate (u + 1) 3 ++ List.replicate v 2)))))) [1]) (cfgT (nxt (a, b, c))) := by
  intro a b c u v hb hc
  match c, b, u with
  | c + 2, b, u =>
    have := hC a b c u v
    unfold cfgT cfg E nxt
    cnorm
    exact this
  | 1, b + 2, u =>
    have := hB a b u v
    unfold cfgT cfg E nxt
    cnorm
    exact this
  | 1, 1, 0 =>
    have := hA a v
    unfold cfgT cfg E nxt
    cnorm
    exact this
  | 1, 1, u + 1 =>
    have := hA' a u v
    unfold cfgT cfg E nxt
    cnorm
    exact this
  | 0, _, _ => omega
  | 1, 0, _ => omega

/-! ## One composition -/

/-- The four tests. -/
def Perf (a b c : Nat) : Prop :=
  ZC.IsSquare (a * a + b * b) ∧ ZC.IsSquare (a * a + c * c) ∧ ZC.IsSquare (b * b + c * c) ∧
    ZC.IsSquare (a * a + b * b + c * c)

theorem sq_pos (a : Nat) : 0 < (a + 1) * (a + 1) := Nat.mul_pos (by omega) (by omega)

/-- A composition `(a, b, c)` passes all four tests to `T = 14`, or moves on to the next. -/
theorem comp (a b c : Nat) :
    (Perf (a + 1) (b + 1) (c + 1) → LL.Reach (cfg 0 (a + 1) (b + 1) (c + 1) 1) (cfg 0 (a + 1) (b + 1) (c + 1) 14)) ∧
    (¬ Perf (a + 1) (b + 1) (c + 1) → ∃ n, 0 < n ∧
      LL.zrun n (cfg 0 (a + 1) (b + 1) (c + 1) 1) = some (cfgT (nxt (a + 1, b + 1, c + 1)))) := by
  have pa := sq_pos a
  have pb := sq_pos b
  have pc := sq_pos c
  have c1 := cnt1 0 (a + 1) (b + 1) (c + 1)
  have s1 := (xA 0 a (b + 1) (c + 1) 1).trans ((cnt2 _ _ _ _).trans (xB _ (a + 1) b (c + 1) 2))
  have s2 := (cnt4 0 _ _ _).trans ((xA 0 a (b + 1) (c + 1) 4).trans ((cnt5 _ _ _ _).trans (xC _ (a + 1) (b + 1) c 5)))
  have s3 := (cnt7 0 _ _ _).trans ((xB 0 (a + 1) b (c + 1) 7).trans ((cnt8 _ _ _ _).trans (xC _ (a + 1) (b + 1) c 8)))
  have s4 := (cnt10 0 _ _ _).trans ((xA 0 a (b + 1) (c + 1) 10).trans ((cnt11 _ _ _ _).trans
    ((xB _ (a + 1) b (c + 1) 11).trans ((cnt12 _ _ _ _).trans (xC _ (a + 1) (b + 1) c 12)))))
  simp only [Nat.zero_add] at s1 s2 s3 s4
  obtain ⟨q3s, q3f⟩ := stepQ (a + 1) (b + 1) (c + 1) 3 ((a + 1) * (a + 1) + (b + 1) * (b + 1)) (by omega) _
    (cnt3 _ _ _ _)
    fun u v => nxGo 3 nxC3 nxB3 nxA3 nxA3' (a + 1) (b + 1) (c + 1) u v (by omega) (by omega)
  obtain ⟨q6s, q6f⟩ := stepQ (a + 1) (b + 1) (c + 1) 6 ((a + 1) * (a + 1) + (c + 1) * (c + 1)) (by omega) _
    (cnt6 _ _ _ _)
    fun u v => nxGo 6 nxC6 nxB6 nxA6 nxA6' (a + 1) (b + 1) (c + 1) u v (by omega) (by omega)
  obtain ⟨q9s, q9f⟩ := stepQ (a + 1) (b + 1) (c + 1) 9 ((b + 1) * (b + 1) + (c + 1) * (c + 1)) (by omega) _
    (cnt9 _ _ _ _)
    fun u v => nxGo 9 nxC9 nxB9 nxA9 nxA9' (a + 1) (b + 1) (c + 1) u v (by omega) (by omega)
  obtain ⟨q13s, q13f⟩ := stepQ (a + 1) (b + 1) (c + 1) 13 ((a + 1) * (a + 1) + (b + 1) * (b + 1) + (c + 1) * (c + 1)) (by omega) _
    (cnt13 _ _ _ _)
    fun u v => nxGo 13 nxC13 nxB13 nxA13 nxA13' (a + 1) (b + 1) (c + 1) u v (by omega) (by omega)
  refine ⟨fun ⟨p1, p2, p3, p4⟩ => ?_, fun hp => ?_⟩
  · exact c1.trans (s1.trans ((q3s p1).trans (s2.trans ((q6s p2).trans (s3.trans ((q9s p3).trans
      (s4.trans (q13s p4))))))))
  · obtain ⟨n1, hn1, e1⟩ := reach_pos c1 (by show QCuboid.«C0» ≠ QCuboid.«MK»; decide)
    have : LL.Reach (hdR QCuboid.«MK» (List.replicate 0 3 ++ [1]) (List.replicate (a + 1) 3 ++
        1 :: (List.replicate (b + 1) 3 ++ 1 :: (List.replicate (c + 1) 3 ++ [1, 3, 1, 3, 1]))))
        (cfgT (nxt (a + 1, b + 1, c + 1))) := by
      by_cases p1 : ZC.IsSquare ((a + 1) * (a + 1) + (b + 1) * (b + 1))
      · by_cases p2 : ZC.IsSquare ((a + 1) * (a + 1) + (c + 1) * (c + 1))
        · by_cases p3 : ZC.IsSquare ((b + 1) * (b + 1) + (c + 1) * (c + 1))
          · have p4 : ¬ ZC.IsSquare ((a + 1) * (a + 1) + (b + 1) * (b + 1) + (c + 1) * (c + 1)) :=
              fun p4 => hp ⟨p1, p2, p3, p4⟩
            exact s1.trans ((q3s p1).trans (s2.trans ((q6s p2).trans (s3.trans ((q9s p3).trans
              (s4.trans (q13f p4)))))))
          · exact s1.trans ((q3s p1).trans (s2.trans ((q6s p2).trans (s3.trans (q9f p3)))))
        · exact s1.trans ((q3s p1).trans (s2.trans (q6f p2)))
      · exact s1.trans (q3f p1)
    obtain ⟨n2, e2⟩ := this
    have e1' : LL.zrun n1 (cfg 0 (a + 1) (b + 1) (c + 1) 1) = _ := e1
    exact ⟨n1 + n2, by omega, by rw [LTM.zrun_add, e1']; exact e2⟩

/-! ## Every composition comes -/

/-- `n` steps of `nxt`. -/
def it : Nat → Nat × Nat × Nat → Nat × Nat × Nat
  | 0, x => x
  | n + 1, x => nxt (it n x)

theorem it_add (m x : Nat × Nat × Nat → Nat × Nat × Nat := id) : ∀ (k n : Nat) (y : Nat × Nat × Nat),
    it (k + n) y = it n (it k y) := by
  intro k n
  induction n with
  | zero => intro y; rfl
  | succ n ih => intro y; show nxt (it (k + n) y) = nxt (it n (it k y)); rw [ih]

theorem inner : ∀ j a b c, 0 < c → it j (a, b, c + j) = (a, b + j, c) := by
  intro j
  induction j with
  | zero => intro a b c _; rfl
  | succ j ih =>
    intro a b c hc
    obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
    show nxt (it j (a, b, c + 1 + (j + 1))) = _
    rw [show c + 1 + (j + 1) = c + 2 + j by omega, ih a b (c + 2) (by omega)]
    rfl

/-- `(1, 1, m + 1)` reaches `(k + 1, 1, m + 1 - k)`. -/
theorem walk (m : Nat) : ∀ k, k ≤ m → ∃ n, it n (1, 1, m + 1) = (k + 1, 1, m + 1 - k) := by
  intro k
  induction k with
  | zero => intro _; exact ⟨0, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨n, hn⟩ := ih (by omega)
    refine ⟨n + (m - k + 1), ?_⟩
    rw [it_add, hn, show m + 1 - k = 1 + (m - k) by omega]
    show nxt (it (m - k) _) = _
    rw [inner _ _ _ _ (by omega), show 1 + (m - k) = m - k - 1 + 2 by omega]
    show (k + 1 + 1, 1, m - k - 1 + 1) = _
    congr 2
    omega

theorem reach_all (a b c : Nat) : ∃ n, it n (1, 1, 1) = (a + 1, b + 1, c + 1) := by
  -- `(1, 1, 1)` reaches `(1, 1, m + 1)` for every `m`
  have hs : ∀ m, ∃ n, it n (1, 1, 1) = (1, 1, m + 1) := by
    intro m
    induction m with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨n', hn'⟩ := walk m m (Nat.le_refl _)
      refine ⟨n + n' + 1, ?_⟩
      show nxt (it (n + n') _) = _
      rw [it_add, hn, hn', Nat.add_sub_cancel_left]
      rfl
  obtain ⟨n, hn⟩ := hs (a + b + c)
  obtain ⟨n', hn'⟩ := walk (a + b + c) a (by omega)
  refine ⟨n + n' + b, ?_⟩
  rw [it_add, it_add, hn, hn', show a + b + c + 1 - a = c + 1 + b by omega, inner _ _ _ _ (by omega)]
  rw [Nat.add_comm 1 b]

def Pos (x : Nat × Nat × Nat) : Prop := 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2

theorem it_pos : ∀ n, Pos (it n (1, 1, 1)) := by
  intro n
  induction n with
  | zero => exact ⟨by decide, by decide, by decide⟩
  | succ n ih =>
    show Pos (nxt (it n (1, 1, 1)))
    generalize it n (1, 1, 1) = x at ih ⊢
    obtain ⟨a, b, c⟩ := x
    obtain ⟨ha, hb, hc⟩ := ih
    simp only at ha hb hc
    rcases c with _ | _ | c
    · omega
    · rcases b with _ | _ | b
      · omega
      · exact ⟨by show 0 < 1; omega, by show 0 < 1; omega, by show 0 < a + 1; omega⟩
      · exact ⟨by show 0 < a + 1; omega, by show 0 < 1; omega, by show 0 < b + 1; omega⟩
    · exact ⟨ha, by show 0 < b + 1; omega, by show 0 < c + 1; omega⟩

/-! ## The run -/

def PerfT (x : Nat × Nat × Nat) : Prop := Perf x.1 x.2.1 x.2.2

theorem compT (x : Nat × Nat × Nat) (hx : Pos x) :
    (PerfT x → LL.Reach (cfgT x) (cfg 0 x.1 x.2.1 x.2.2 14)) ∧
    (¬ PerfT x → ∃ n, 0 < n ∧ LL.zrun n (cfgT x) = some (cfgT (nxt x))) := by
  obtain ⟨a, b, c⟩ := x
  obtain ⟨ha, hb, hc⟩ := hx
  obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by simp at ha; omega⟩
  obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by simp at hb; omega⟩
  obtain ⟨c, rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by simp at hc; omega⟩
  exact comp a b c

/-- Without a perfect cuboid among the first `n` compositions, the machine reaches the `n`-th. -/
theorem reachTrip : ∀ n, (∀ n' < n, ¬ PerfT (it n' (1, 1, 1))) → ∃ k, n ≤ k ∧
    LL.zconf k = some (cfgT (it n (1, 1, 1))) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨m, hm⟩ : LL.Reach ⟨0, blank, blank⟩ (cfgT (1, 1, 1)) := init
    exact ⟨0 + m, Nat.zero_le _, (zconf_add LL 0 m rfl hm).1⟩
  | succ n ih =>
    intro hnp
    obtain ⟨k, hk, h⟩ := ih fun n' hn' => hnp n' (by omega)
    obtain ⟨m, hm, e⟩ := (compT _ (it_pos n)).2 (hnp n (by omega))
    exact ⟨k + m, by omega, (zconf_add LL k m h e).1⟩

theorem hd_R0 (q : Nat) (X R : List Nat) (a : Nat) : (hd q (X ++ [a]) R).R 0 = a := by
  simp [hd, atL, SC.den, dL, Item.den, map_id_app, Fn.app]
  rfl

theorem haltAt (n : Nat) (hp : PerfT (it n (1, 1, 1))) (hnp : ∀ n' < n, ¬ PerfT (it n' (1, 1, 1))) :
    ∃ k c, cuboidLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ cuboidHalt := by
  obtain ⟨k, -, h⟩ := reachTrip n hnp
  have h1 := (compT _ (it_pos n)).1 hp
  obtain ⟨m, hm⟩ := h1.trans (cnt14 0 _ _ _)
  obtain ⟨c', hc, hrel⟩ := zconf_rel LL (k + m) _ (zconf_add LL k m h hm).1
  refine ⟨k + m, c', hc, ?_⟩
  have h1 : c'.q = 9 := by rw [hrel.q]; rfl
  have h2 : c'.tape c'.head = 1 := by
    have := hrel.R 0
    simp at this
    rw [this]
    have e := hd_R0 QCuboid.«C14» (List.replicate 0 3 ++ 1 :: (List.replicate (it n (1, 1, 1)).1 3 ++ 1 ::
      (List.replicate (it n (1, 1, 1)).2.1 3 ++ 1 :: List.replicate (it n (1, 1, 1)).2.2 3))) (List.replicate 14 3 ++ [1, 3, 1]) 1
    simp only [List.append_assoc, List.cons_append] at e
    exact e
  rw [h1, h2]
  simp [cuboidHalt]

theorem haltOf : ∀ n, (∃ r ≤ n, PerfT (it r (1, 1, 1))) →
    ∃ k c, cuboidLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ cuboidHalt := by
  intro n
  induction n with
  | zero =>
    rintro ⟨r, hr, hp⟩
    obtain rfl : r = 0 := by omega
    exact haltAt 0 hp fun r' h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro ⟨r, hr, hp⟩
    by_cases h : ∃ r' ≤ n, PerfT (it r' (1, 1, 1))
    · exact ih h
    · have hr' : r = n + 1 := by
        refine Nat.le_antisymm hr (Nat.not_lt.1 fun hlt => h ⟨r, by omega, hp⟩)
      subst hr'
      exact haltAt (n + 1) hp fun r' hr' hp' => h ⟨r', by omega, hp'⟩

end ZP.Cub

/-- The perfect-cuboid machine halts iff a perfect cuboid exists. -/
theorem ZC.cuboidHalts_iff : ZC.Halts ZC.cuboidMachine ↔ ¬ ZC.NoPerfectCuboid := by
  refine ZP.cuboid_halts_iff ZC.NoPerfectCuboid (fun hN k => ?_) (fun hN => ?_)
  · obtain ⟨k', hk, h⟩ := ZP.Cub.reachTrip k fun n _ hp => by
      obtain ⟨ha, hb, hc⟩ := ZP.Cub.it_pos n
      exact hN _ _ _ ha hb hc hp
    obtain ⟨y, hy⟩ := ZP.Cry.zconf_pre' _ k (k' - k) _ (by rw [Nat.add_sub_cancel' hk]; exact h)
    obtain ⟨c, hc, -⟩ := ZP.zconf_rel _ k y hy
    exact ⟨c, hc⟩
  · have : ∃ a b c, ZP.Cub.Perf (a + 1) (b + 1) (c + 1) := Classical.byContradiction fun h =>
      hN fun a b c ha hb hc hp => h ⟨a - 1, b - 1, c - 1, by
        rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb, Nat.sub_add_cancel hc]; exact hp⟩
    obtain ⟨a, b, c, hp⟩ := this
    obtain ⟨n, hn⟩ := ZP.Cub.reach_all a b c
    exact ZP.Cub.haltOf n ⟨n, Nat.le_refl _, by rw [ZP.Cub.PerfT, hn]; exact hp⟩
