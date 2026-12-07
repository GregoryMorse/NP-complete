module

public import ZP.Cryptid.ErdosMoserSeg
public import ZP.Cryptid.CertErdosMoser

@[expose] public section

/-!
# The Erdős–Moser machine halts iff `1^k + ⋯ + (m - 1)^k = m^k` for some `m`, `k ≥ 2`

`erdosMoserLogic` (`cryptids/erdosmoser.py`) keeps the pairs `(i, i^k)`, `i = 1, …, m`, as
`1^i M 1^(i^k) M`, the list ended by an `M`. A multiply pass (`(b, p) ↦ (b, b p)`, the new list
built beyond the old one) raises `k`; the compare marks a unit of `P = m^k` and a unit of
`S = 1^k + ⋯ + (m - 1)^k` in turn: `S > P` multiplies again, `S < P` resets the list to the pairs
`(i, i)`, `i = 1, …, m + 1`, and `S = P` is the specified halt. `S / P` decreases strictly in `k`
and `S ≤ P` from `k = (m - 1)² + 2` on, so every `m` is left. The segments are
`ZP/Cryptid/ErdosMoserSeg.lean` (`formal/scripts/gen_erdosmoser.py`).
-/

namespace ZP.EM

open ZP.Cry

/-- List normal form. -/
macro "cnorm" : tactic => `(tactic| simp only [List.append_assoc, List.cons_append, List.nil_append,
  List.append_nil, List.singleton_append, List.replicate_succ, List.replicate_zero, rep_cons_comm] at *)

/-- Word-membership side goals; `wt_extra` is extended below with the tape lemmas. -/
syntax "wt_extra" : tactic
macro_rules | `(tactic| wt_extra) => `(tactic| fail)

macro "wt" : tactic => `(tactic| repeat (first
  | exact W123.nil | exact W13.nil | assumption | exact W13.w ‹_› | exact W123.rep (by decide)
  | wt_extra
  | exact W13.rep (by decide) | refine W13.app ?_ ?_ | refine W123.app ?_ ?_
  | refine W13.cons (by decide) ?_ | refine W123.cons (by decide) ?_))

/-! ## The tape -/

/-- A pair `(b, x, y)`: `1^b M`, then the power with its last `y` units marked: `1^x 0^y M`. -/
def mp (q : Nat × Nat × Nat) : List Nat :=
  List.replicate q.1 3 ++ 1 :: (List.replicate q.2.1 3 ++ List.replicate q.2.2 2 ++ [1])

/-- Pairs, the last one first. -/
def F : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | q :: qs => F qs ++ mp q

theorem F_cons (q : Nat × Nat × Nat) (qs : List (Nat × Nat × Nat)) : F (q :: qs) = F qs ++ mp q := rfl

theorem F_snoc (q : Nat × Nat × Nat) : ∀ qs, F (qs ++ [q]) = mp q ++ F qs
  | [] => by simp [F]
  | q' :: qs => by rw [List.cons_append, F_cons, F_snoc q qs, F_cons, List.append_assoc]

theorem mp_w (q : Nat × Nat × Nat) : W123 (mp q) := by unfold mp; wt
theorem F_w : ∀ qs, W123 (F qs)
  | [] => W123.nil
  | q :: qs => W123.app (F_w qs) (mp_w q)

macro_rules | `(tactic| wt_extra) => `(tactic| first | exact F_w _ | exact mp_w _)

/-- Unmarked pairs: `y = 0`, `b ≥ 1`, `x ≥ 1`. -/
def Um (qs : List (Nat × Nat × Nat)) : Prop := ∀ q ∈ qs, 1 ≤ q.1 ∧ 1 ≤ q.2.1 ∧ q.2.2 = 0

theorem mpU_w (b p : Nat) : W13 (mp (b, p, 0)) := by unfold mp; simp only [List.replicate_zero]; wt
theorem FU_w : ∀ qs, Um qs → W13 (F qs)
  | [], _ => W13.nil
  | (b, p, y) :: qs, h => by
    obtain ⟨-, -, rfl⟩ := h _ (List.mem_cons_self ..)
    exact W13.app (FU_w qs fun q hq => h q (List.mem_cons_of_mem _ hq)) (mpU_w b p)

/-! ## The multiply pass -/

theorem cbLoop (W : List Nat) (hW : W13 W) : ∀ j i,
    LL.Reach (hdR QErdosMoser.«CB» (List.replicate i 2) (List.replicate j 3 ++ W))
      (hdR QErdosMoser.«CB» (List.replicate (i + j) 2) (W ++ List.replicate j 3)) := by
  intro j
  induction j generalizing W with
  | zero => intro i; simpa using LTM.Reach.refl LL _
  | succ j ih =>
    intro i
    have h1 := cbStep (List.replicate j 3 ++ W) i (by wt)
    have h2 := ih (W ++ [3]) (by wt) (i + 1)
    rw [show i + 1 + j = i + (j + 1) by omega] at h2
    cnorm
    exact h1.trans h2

theorem cb2Loop (e f : Nat) (Y : List Nat) (hY : W13 Y) : ∀ j i,
    LL.Reach (hdR QErdosMoser.«CB2» (List.replicate i 2)
        (List.replicate j 3 ++ 1 :: (List.replicate e 0 ++ (List.replicate f 3 ++ 1 :: Y))))
      (hdR QErdosMoser.«CB2» (List.replicate (i + j) 2)
        (1 :: (List.replicate e 0 ++ (List.replicate f 3 ++ 1 :: (Y ++ List.replicate j 3))))) := by
  intro j
  induction j generalizing Y with
  | zero => intro i; simpa using LTM.Reach.refl LL _
  | succ j ih =>
    intro i
    have h1 := cb2Step Y i j e f hY
    have h2 := ih (Y ++ [3]) (by wt) (i + 1)
    rw [show i + 1 + j = i + (j + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- The units of `p`: one copy of `b + 1` each. -/
theorem puLoop (b : Nat) : ∀ f e Y, W13 Y →
    LL.Reach (hdR QErdosMoser.«PU» (List.replicate (b + 1) 3 ++ [1])
        (List.replicate e 0 ++ (List.replicate f 3 ++ 1 :: Y)))
      (hdR QErdosMoser.«PU» (List.replicate (b + 1) 3 ++ [1])
        (List.replicate (e + f) 0 ++ 1 :: (Y ++ List.replicate (f * (b + 1)) 3))) := by
  intro f
  induction f with
  | zero => intro e Y _; simpa using LTM.Reach.refl LL _
  | succ f ih =>
    intro e Y hY
    have h1 := puErase Y (b + 1) e f hY
    have h2 := cb2Loop (e + 1) f Y hY (b + 1) 0
    have h3 := cb2End (Y ++ List.replicate (b + 1) 3) b (e + 1) f (by wt)
    have h4 := ih (e + 1) (Y ++ List.replicate (b + 1) 3) (by wt)
    rw [show e + 1 + f = e + (f + 1) by omega] at h4
    rw [show (f + 1) * (b + 1) = (b + 1) + f * (b + 1) by rw [Nat.succ_mul, Nat.add_comm],
      ← List.replicate_append_replicate (n := b + 1) (m := f * (b + 1))]
    rw [Nat.zero_add] at h2
    cnorm
    exact h1.trans (h2.trans (h3.trans h4))

/-- `(b, p) ↦ (b, b p)`, the new pair at the end. -/
theorem mulPair (b p : Nat) (Z : List Nat) (hZ : W13 Z) :
    LL.Reach (hdR QErdosMoser.«MU0» [] (mp (b + 1, p + 1, 0) ++ Z))
      (hdR QErdosMoser.«MU0» [] (Z ++ mp (b + 1, (b + 1) * (p + 1), 0))) := by
  have h1 := mu0 (List.replicate b 3 ++ 1 :: (List.replicate (p + 1) 3 ++ 1 :: Z)) 0 (by wt)
  have h2 := cbLoop (1 :: (List.replicate (p + 1) 3 ++ 1 :: (Z ++ [3]))) (by wt) b 1
  have h3 := cbEnd (Z ++ List.replicate (b + 1) 3) b (p + 1) (by wt)
  have h4 := puLoop b (p + 1) 0 (Z ++ List.replicate (b + 1) 3 ++ [1]) (by wt)
  have h5 := puEnd (Z ++ List.replicate (b + 1) 3 ++ 1 :: List.replicate ((p + 1) * (b + 1)) 3) (b + 1) p
    (by wt)
  rw [Nat.add_comm 1 b] at h2
  rw [Nat.zero_add] at h4
  rw [Nat.mul_comm (b + 1)]
  unfold mp
  cnorm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

def mul (q : Nat × Nat × Nat) : Nat × Nat × Nat := (q.1, q.1 * q.2.1, 0)

theorem mulPass : ∀ qs, Um qs → ∀ Z, W13 Z →
    LL.Reach (hdR QErdosMoser.«MU0» [] (F qs ++ Z)) (hdR QErdosMoser.«MU0» [] (Z ++ F (qs.map mul)))
  | [], _, Z, _ => by simpa [F] using LTM.Reach.refl LL _
  | (b, p, y) :: qs, h, Z, hZ => by
    obtain ⟨hb, hp, rfl⟩ := h _ (List.mem_cons_self ..)
    have hqs : Um qs := fun q hq => h q (List.mem_cons_of_mem _ hq)
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by simp at hb; omega⟩
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by simp at hp; omega⟩
    have h1 := mulPass qs hqs (mp (b + 1, p + 1, 0) ++ Z) (W13.app (mpU_w _ _) hZ)
    have h2 := mulPair b p (Z ++ F (qs.map mul)) (W13.app hZ (FU_w _ ?_))
    · rw [List.map_cons, F_cons, List.append_assoc]
      rw [List.append_assoc] at h1 h2
      exact h1.trans h2
    · intro q hq
      obtain ⟨q', hq', rfl⟩ := List.mem_map.1 hq
      obtain ⟨h1, h2, -⟩ := hqs q' hq'
      exact ⟨h1, Nat.mul_le_mul h1 h2, rfl⟩

/-! ## The compare -/

/-- The units of the powers. -/
def sumP : List (Nat × Nat × Nat) → Nat
  | [] => 0
  | q :: qs => q.2.1 + sumP qs

/-- Pairs (the last first, unmarked) with their last `s` units of power marked. -/
def mkS : List (Nat × Nat × Nat) → Nat → List (Nat × Nat × Nat)
  | [], _ => []
  | (b, p, _) :: qs, s => if s ≤ p then (b, p - s, s) :: qs else (b, 0, p) :: mkS qs (s - p)

/-- The tape of pairs up to (not with) the final `M`. -/
def Fm : List (Nat × Nat × Nat) → List Nat
  | [] => []
  | q :: qs => F qs ++ (List.replicate q.1 3 ++ 1 :: (List.replicate q.2.1 3 ++ List.replicate q.2.2 2))

theorem F_Fm : ∀ qs, qs ≠ [] → F qs = Fm qs ++ [1]
  | [], h => absurd rfl h
  | q :: qs, _ => by simp [F, Fm, mp]

theorem mkS_ne : ∀ qs s, qs ≠ [] → mkS qs s ≠ []
  | [], _, h => absurd rfl h
  | (b, p, y) :: qs, s, _ => by
    unfold mkS
    split <;> simp

theorem mkS_zero : ∀ qs, Um qs → mkS qs 0 = qs
  | [], _ => rfl
  | (b, p, y) :: qs, h => by
    obtain ⟨-, -, rfl⟩ := h _ (List.mem_cons_self ..)
    simp [mkS]

theorem mkS_le {b p y s : Nat} {qs : List (Nat × Nat × Nat)} (h : s ≤ p) :
    mkS ((b, p, y) :: qs) s = (b, p - s, s) :: qs := by simp [mkS, h]

theorem mkS_ge {b p y s : Nat} {qs : List (Nat × Nat × Nat)} (hq : Um qs) (h : p ≤ s) :
    mkS ((b, p, y) :: qs) s = (b, 0, p) :: mkS qs (s - p) := by
  rcases Nat.lt_or_eq_of_le h with h | rfl
  · simp [mkS, Nat.not_le.2 h]
  · rw [mkS_le (Nat.le_refl _)]; simp [mkS_zero _ hq]

theorem Fm_w : ∀ qs, W123 (Fm qs)
  | [] => W123.nil
  | q :: qs => by unfold Fm; exact W123.app (F_w _) (by wt)

macro_rules | `(tactic| wt_extra) => `(tactic| exact Fm_w _)

theorem sumP_pos : ∀ qs, Um qs → qs ≠ [] → 0 < sumP qs
  | [], _, h => absurd rfl h
  | q :: qs, h, _ => by
    have := (h q (List.mem_cons_self ..)).2.1
    simp only [sumP]
    omega

theorem Um_tail {q : Nat × Nat × Nat} {qs : List (Nat × Nat × Nat)} (h : Um (q :: qs)) : Um qs :=
  fun q' hq => h q' (List.mem_cons_of_mem _ hq)

/-- A unit of `S` left: the last one is marked, back to `P`. -/
theorem spSearch : ∀ qs, Um qs → ∀ s, s < sumP qs → ∀ Rt, W123 Rt →
    LL.Reach (hd QErdosMoser.«SPa» (Fm (mkS qs s)) (1 :: (Rt ++ [1])))
      (hd QErdosMoser.«C0» (F (mkS qs (s + 1)) ++ Rt) [1])
  | [], _, s, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | (b, p, y) :: qs, h, s, hs, Rt, hR => by
    obtain ⟨-, -, rfl⟩ := h _ (List.mem_cons_self ..)
    simp only [sumP] at hs
    by_cases hsp : s < p
    · obtain ⟨x, rfl⟩ : ∃ x, p = s + x + 1 := ⟨p - s - 1, by omega⟩
      rw [mkS_le (by omega), mkS_le (by omega), show s + x + 1 - s = x + 1 by omega,
        show s + x + 1 - (s + 1) = x by omega]
      have h1 := spMark (F qs) Rt b x s (F_w _) hR
      simp only [Fm, F, mp]
      cnorm
      exact h1
    · have hne : qs ≠ [] := by rintro rfl; simp [sumP] at hs; omega
      rw [mkS_ge (Um_tail h) (by omega), mkS_ge (Um_tail h) (by omega), show s + 1 - p = s - p + 1 by omega]
      obtain ⟨u, rfl⟩ : ∃ u, p = u + 1 := ⟨p - 1, by have := (h _ (List.mem_cons_self ..)).2.1; simp at this; omega⟩
      have h1 := spSkip (Fm (mkS qs (s - (u + 1)))) (1 :: (Rt ++ [1])) b u (Fm_w _) (by wt)
      have h2 := spSearch qs (Um_tail h) (s - (u + 1)) (by omega)
        (List.replicate b 3 ++ 1 :: (List.replicate (u + 1) 2 ++ 1 :: Rt)) (by wt)
      rw [F_Fm _ (mkS_ne _ _ hne)] at h2
      simp only [Fm, F, mp]
      simp only [F_Fm _ (mkS_ne _ _ hne)]
      cnorm
      exact h1.trans h2

/-- `S` used up first: `S < P`, to the unmarking walk. -/
theorem spAll : ∀ qs, Um qs → qs ≠ [] → ∀ Rt, W123 Rt →
    LL.Reach (hd QErdosMoser.«SPa» (Fm (mkS qs (sumP qs))) (1 :: (Rt ++ [1])))
      (hd QErdosMoser.«LS2» (F (mkS qs (sumP qs)) ++ Rt ++ [1]) [])
  | [], _, h, _, _ => absurd rfl h
  | (b, p, y) :: qs, h, _, Rt, hR => by
    obtain ⟨-, hp, rfl⟩ := h _ (List.mem_cons_self ..)
    obtain ⟨u, rfl⟩ : ∃ u, p = u + 1 := ⟨p - 1, by simp at hp; omega⟩
    simp only [sumP]
    rw [mkS_ge (Um_tail h) (by omega), Nat.add_sub_cancel_left]
    rcases qs with _ | ⟨q, qs⟩
    · have h1 := spEnd (1 :: (Rt ++ [1])) b u (by wt)
      have h2 := lsRun [] (List.replicate b 3 ++ 1 :: (List.replicate u 2 ++ 2 :: 1 :: (Rt ++ [1])))
        W123.nil (by wt)
      simp only [Fm, F, mp, mkS]
      cnorm
      exact h1.trans h2
    · have hne : q :: qs ≠ [] := List.cons_ne_nil _ _
      have h1 := spSkip (Fm (mkS (q :: qs) (sumP (q :: qs)))) (1 :: (Rt ++ [1])) b u (Fm_w _) (by wt)
      have h2 := spAll (q :: qs) (Um_tail h) hne
        (List.replicate b 3 ++ 1 :: (List.replicate (u + 1) 2 ++ 1 :: Rt)) (by wt)
      simp only [Fm, F_cons, mp]
      simp only [F_Fm _ (mkS_ne _ _ hne)] at h2 ⊢
      cnorm
      exact h1.trans h2

/-- `P` used up, a unit of `S` left: `S > P`, to the unmarking walk. -/
theorem sqSearch : ∀ qs, Um qs → ∀ s, s < sumP qs → ∀ Rt, W123 Rt →
    LL.Reach (hd QErdosMoser.«SQa» (Fm (mkS qs s)) Rt) (hd QErdosMoser.«GR2» (Fm (mkS qs s) ++ Rt) [])
  | [], _, s, hs, _, _ => absurd hs (Nat.not_lt_zero _)
  | (b, p, y) :: qs, h, s, hs, Rt, hR => by
    obtain ⟨-, -, rfl⟩ := h _ (List.mem_cons_self ..)
    simp only [sumP] at hs
    by_cases hsp : s < p
    · obtain ⟨x, rfl⟩ : ∃ x, p = s + x + 1 := ⟨p - s - 1, by omega⟩
      rw [mkS_le (by omega), show s + x + 1 - s = x + 1 by omega]
      have h1 := sqFound (F qs ++ (List.replicate b 3 ++ 1 :: List.replicate x 3)) Rt s (by wt)
        hR
      have h2 := grRun (F qs ++ (List.replicate b 3 ++ 1 :: List.replicate x 3) ++ [3])
        (List.replicate s 2 ++ Rt) (by wt) (by wt)
      simp only [Fm]
      cnorm
      exact h1.trans h2
    · have hne : qs ≠ [] := by rintro rfl; simp [sumP] at hs; omega
      rw [mkS_ge (Um_tail h) (by omega)]
      have h1 := sqSkip (Fm (mkS qs (s - p))) Rt b p (Fm_w _) hR
      have h2 := sqSearch qs (Um_tail h) (s - p) (by omega)
        (1 :: (List.replicate b 3 ++ 1 :: (List.replicate p 2 ++ Rt))) (by wt)
      simp only [Fm]
      simp only [F_Fm _ (mkS_ne _ _ hne)]
      cnorm
      exact h1.trans h2

/-- `P` and `S` used up together: `S = P`, the specified halt. -/
theorem sqAll : ∀ qs, Um qs → qs ≠ [] → ∀ Rt, W123 Rt →
    LL.Reach (hd QErdosMoser.«SQa» (Fm (mkS qs (sumP qs))) Rt)
      (hd QErdosMoser.«SQb» [] (Fm (mkS qs (sumP qs)) ++ Rt))
  | [], _, h, _, _ => absurd rfl h
  | (b, p, y) :: qs, h, _, Rt, hR => by
    obtain ⟨-, -, rfl⟩ := h _ (List.mem_cons_self ..)
    simp only [sumP]
    rw [mkS_ge (Um_tail h) (by omega), Nat.add_sub_cancel_left]
    rcases qs with _ | ⟨q, qs⟩
    · have h1 := sqHalt Rt b p hR
      simp only [Fm, F, mkS]
      cnorm
      exact h1
    · have hne : q :: qs ≠ [] := List.cons_ne_nil _ _
      have h1 := sqSkip (Fm (mkS (q :: qs) (sumP (q :: qs)))) Rt b p (Fm_w _) hR
      have h2 := sqAll (q :: qs) (Um_tail h) hne
        (1 :: (List.replicate b 3 ++ 1 :: (List.replicate p 2 ++ Rt))) (by wt)
      simp only [Fm]
      simp only [F_Fm _ (mkS_ne _ _ hne)]
      cnorm
      exact h1.trans h2

/-! ## Unmarking -/

def um (q : Nat × Nat × Nat) : Nat × Nat × Nat := (q.1, q.2.1 + q.2.2, 0)

theorem um_Um : ∀ qs, Um qs → qs.map um = qs
  | [], _ => rfl
  | (b, p, y) :: qs, h => by
    obtain ⟨-, -, rfl⟩ := h _ (List.mem_cons_self ..)
    simp [um, um_Um qs (Um_tail h)]

theorem um_mkS : ∀ qs, Um qs → ∀ s, (mkS qs s).map um = qs
  | [], _, _ => rfl
  | (b, p, y) :: qs, h, s => by
    obtain ⟨-, -, rfl⟩ := h _ (List.mem_cons_self ..)
    by_cases hs : s ≤ p
    · rw [mkS_le hs, List.map_cons, um_Um qs (Um_tail h)]
      simp [um]
      omega
    · rw [mkS_ge (Um_tail h) (by omega), List.map_cons, um_mkS qs (Um_tail h)]
      simp [um]

theorem grWalk : ∀ qs X R, W123 X → W123 R →
    LL.Reach (hd QErdosMoser.«GR2» (X ++ F qs) R) (hd QErdosMoser.«GR2» X (F (qs.map um) ++ R))
  | [], X, R, _, _ => by simpa [F] using LTM.Reach.refl LL _
  | (b, x, y) :: qs, X, R, hX, hR => by
    have h1 := grPair (X ++ F qs) R b x y (W123.app hX (F_w _)) hR
    have h2 := grWalk qs X (List.replicate b 3 ++ 1 :: (List.replicate x 3 ++ (List.replicate y 3 ++ 1 :: R)))
      hX (by wt)
    simp only [List.map_cons, F_cons, mp, um, ← List.replicate_append_replicate (n := x) (m := y)]
    cnorm
    exact h1.trans h2

theorem lsWalk : ∀ qs X R, W123 X → W123 R →
    LL.Reach (hd QErdosMoser.«LS2» (X ++ F qs) R) (hd QErdosMoser.«LS2» X (F (qs.map um) ++ R))
  | [], X, R, _, _ => by simpa [F] using LTM.Reach.refl LL _
  | (b, x, y) :: qs, X, R, hX, hR => by
    have h1 := lsPair (X ++ F qs) R b x y (W123.app hX (F_w _)) hR
    have h2 := lsWalk qs X (List.replicate b 3 ++ 1 :: (List.replicate x 3 ++ (List.replicate y 3 ++ 1 :: R)))
      hX (by wt)
    simp only [List.map_cons, F_cons, mp, um, ← List.replicate_append_replicate (n := x) (m := y)]
    cnorm
    exact h1.trans h2

theorem grFinish (b P x y s : Nat) (qs : List (Nat × Nat × Nat)) (hq : Um qs) (hxy : x + y = P) :
    LL.Reach (hd QErdosMoser.«GR2» (F (mkS qs s) ++ mp (b, x, y) ++ [1]) [])
      (hdR QErdosMoser.«MU0» [] (F ((b, P, 0) :: qs) ++ [1])) := by
  have h1 := grM (F (mkS qs s) ++ mp (b, x, y)) [] (by wt) W123.nil
  have h2 := grWalk ((b, x, y) :: mkS qs s) [] [1] W123.nil (by wt)
  have h3 := grEnd (F (((b, x, y) :: mkS qs s).map um) ++ [1]) (by wt)
  rw [List.map_cons, um_mkS qs hq] at h3 h2
  simp only [um, hxy] at h2 h3
  simp only [F_cons, List.nil_append] at h1 h2 ⊢
  exact h1.trans (h2.trans h3)

theorem lsFinish (b P x y s : Nat) (qs : List (Nat × Nat × Nat)) (hq : Um qs) (hxy : x + y = P) :
    LL.Reach (hd QErdosMoser.«LS2» (F (mkS qs s) ++ mp (b, x, y) ++ [1]) [])
      (hdR QErdosMoser.«RSa» [] (F ((b, P, 0) :: qs) ++ [1])) := by
  have h1 := lsM (F (mkS qs s) ++ mp (b, x, y)) [] (by wt) W123.nil
  have h2 := lsWalk ((b, x, y) :: mkS qs s) [] [1] W123.nil (by wt)
  have h3 := lsEnd (F (((b, x, y) :: mkS qs s).map um) ++ [1]) (by wt)
  rw [List.map_cons, um_mkS qs hq] at h3 h2
  simp only [um, hxy] at h2 h3
  simp only [F_cons, List.nil_append] at h1 h2 ⊢
  exact h1.trans (h2.trans h3)

/-! ## The compare loop -/

/-- The compare of `S = sumP qs` with `P`, `c` units of each marked. -/
theorem cmpLoop (b P : Nat) (qs : List (Nat × Nat × Nat)) (hq : Um qs) (hne : qs ≠ []) : ∀ d c, c + d = P →
    c ≤ sumP qs →
    (sumP qs < P → ∃ s x y, x + y = P ∧ LL.Reach (hd QErdosMoser.«C0» (F (mkS qs c) ++ mp (b, P - c, c)) [1])
      (hd QErdosMoser.«LS2» (F (mkS qs s) ++ mp (b, x, y) ++ [1]) [])) ∧
    (P < sumP qs → ∃ s x y, x + y = P ∧ LL.Reach (hd QErdosMoser.«C0» (F (mkS qs c) ++ mp (b, P - c, c)) [1])
      (hd QErdosMoser.«GR2» (F (mkS qs s) ++ mp (b, x, y) ++ [1]) [])) ∧
    (sumP qs = P → ∃ W, LL.Reach (hd QErdosMoser.«C0» (F (mkS qs c) ++ mp (b, P - c, c)) [1])
      (hd QErdosMoser.«SQb» [] W)) := by
  intro d
  induction d with
  | zero =>
    intro c hc hT
    simp only [Nat.add_zero] at hc
    subst hc
    have h1 := pxGo (Fm (mkS qs c)) b c (Fm_w _)
    rw [Nat.sub_self]
    simp only [F_Fm _ (mkS_ne _ _ hne), mp]
    refine ⟨fun h => absurd hT (by omega), fun h => ⟨c, 0, c, by omega, ?_⟩, fun h => ?_⟩
    · have h2 := sqSearch qs hq c h (1 :: (List.replicate b 3 ++ 1 :: (List.replicate c 2 ++ [1, 1]))) (by wt)
      cnorm
      exact h1.trans h2
    · subst h
      have h2 := sqAll qs hq hne (1 :: (List.replicate b 3 ++ 1 :: (List.replicate (sumP qs) 2 ++ [1, 1])))
        (by wt)
      cnorm
      exact ⟨_, h1.trans h2⟩
  | succ d ih =>
    intro c hc hT
    have e : P - c = d + 1 := by omega
    rw [e]
    have h1 := cpMark (Fm (mkS qs c)) b d c (Fm_w _)
    rcases Nat.lt_or_eq_of_le hT with hT | hT
    · have h2 := spSearch qs hq c hT (mp (b, d, c + 1)) (mp_w _)
      have h12 : LL.Reach (hd QErdosMoser.«C0» (F (mkS qs c) ++ mp (b, d + 1, c)) [1])
          (hd QErdosMoser.«C0» (F (mkS qs (c + 1)) ++ mp (b, P - (c + 1), c + 1)) [1]) := by
        rw [show P - (c + 1) = d by omega]
        simp only [F_Fm _ (mkS_ne _ _ hne), mp] at h2 ⊢
        cnorm
        exact h1.trans h2
      obtain ⟨i1, i2, i3⟩ := ih (c + 1) (by omega) (by omega)
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
      · obtain ⟨s, x, y, hxy, h3⟩ := i1 h
        exact ⟨s, x, y, hxy, h12.trans h3⟩
      · obtain ⟨s, x, y, hxy, h3⟩ := i2 h
        exact ⟨s, x, y, hxy, h12.trans h3⟩
      · obtain ⟨W, h3⟩ := i3 h
        exact ⟨W, h12.trans h3⟩
    · subst hT
      refine ⟨fun _ => ⟨sumP qs, d, sumP qs + 1, by omega, ?_⟩, fun h => absurd h (by omega),
        fun h => absurd h (by omega)⟩
      have h2 := spAll qs hq hne (mp (b, d, sumP qs + 1)) (mp_w _)
      simp only [F_Fm _ (mkS_ne _ _ hne), mp] at h2 ⊢
      cnorm
      exact h1.trans h2

/-! ## The reset pass -/

theorem rbLoop (W : List Nat) (hW : W13 W) : ∀ j i,
    LL.Reach (hdR QErdosMoser.«RB» (List.replicate i 2) (List.replicate j 3 ++ W))
      (hdR QErdosMoser.«RB» (List.replicate (i + j) 2) (W ++ List.replicate j 3)) := by
  intro j
  induction j generalizing W with
  | zero => intro i; simpa using LTM.Reach.refl LL _
  | succ j ih =>
    intro i
    have h1 := rbStep (List.replicate j 3 ++ W) i (by wt)
    have h2 := ih (W ++ [3]) (by wt) (i + 1)
    rw [show i + 1 + j = i + (j + 1) by omega] at h2
    cnorm
    exact h1.trans h2

theorem r2cLoop : ∀ i e Y, W13 Y →
    LL.Reach (hd QErdosMoser.«R2c» (List.replicate i 2) (List.replicate e 0 ++ 1 :: Y))
      (hd QErdosMoser.«R2c» [] (List.replicate (e + i) 0 ++ 1 :: (Y ++ List.replicate i 3))) := by
  intro i
  induction i with
  | zero => intro e Y _; simpa using LTM.Reach.refl LL _
  | succ i ih =>
    intro e Y hY
    have h1 := r2cStep Y i e hY
    have h2 := ih (e + 1) (Y ++ [3]) (by wt)
    rw [show e + 1 + i = e + (i + 1) by omega] at h2
    cnorm
    exact h1.trans h2

/-- `(b, p) ↦ (b + 1, b + 1)`, the new pair at the end. -/
theorem resetPair (b p : Nat) (Z : List Nat) (hZ : W13 Z) :
    LL.Reach (hdR QErdosMoser.«RS0» [] (mp (b + 1, p + 1, 0) ++ Z))
      (hdR QErdosMoser.«RS0» [] (Z ++ mp (b + 2, b + 2, 0))) := by
  have h1 := rs0 (List.replicate b 3 ++ 1 :: (List.replicate (p + 1) 3 ++ 1 :: Z)) 0 (by wt)
  have h2 := rbLoop (1 :: (List.replicate (p + 1) 3 ++ 1 :: (Z ++ [3]))) (by wt) b 1
  have h3 := rbEnd (List.replicate (p + 1) 3 ++ 1 :: (Z ++ [3] ++ List.replicate b 3)) b (by wt)
  have h4 := r2cLoop b 1 (List.replicate (p + 1) 3 ++ 1 :: (Z ++ [3] ++ List.replicate b 3 ++ [3, 1]))
    (by wt)
  have h5 := r2cEnd (Z ++ [3] ++ List.replicate b 3 ++ [3, 1] ++ List.replicate b 3) (1 + b) (p + 1) (by wt)
  rw [Nat.add_comm 1 b] at h2
  unfold mp
  cnorm
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

def inc (q : Nat × Nat × Nat) : Nat × Nat × Nat := (q.1 + 1, q.1 + 1, 0)

theorem rsPass : ∀ qs, Um qs → ∀ Z, W13 Z →
    LL.Reach (hdR QErdosMoser.«RS0» [] (F qs ++ Z)) (hdR QErdosMoser.«RS0» [] (Z ++ F (qs.map inc)))
  | [], _, Z, _ => by simpa [F] using LTM.Reach.refl LL _
  | (b, p, y) :: qs, h, Z, hZ => by
    obtain ⟨hb, hp, rfl⟩ := h _ (List.mem_cons_self ..)
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by simp at hb; omega⟩
    obtain ⟨p, rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by simp at hp; omega⟩
    have h1 := rsPass qs (Um_tail h) (mp (b + 1, p + 1, 0) ++ Z) (W13.app (mpU_w _ _) hZ)
    have h2 := resetPair b p (Z ++ F (qs.map inc)) (W13.app hZ (FU_w _ ?_))
    · rw [List.map_cons, F_cons, List.append_assoc]
      rw [List.append_assoc] at h1 h2
      exact h1.trans h2
    · intro q hq
      obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
      exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, rfl⟩

/-- The reset: the pairs `(i, i)`, `i = 1, …, m + 1`. -/
theorem reset (qs : List (Nat × Nat × Nat)) (hq : Um qs) :
    LL.Reach (hdR QErdosMoser.«RSa» [] (F qs ++ [1]))
      (hdR QErdosMoser.«MU0» [] (F (qs.map inc ++ [(1, 1, 0)]) ++ [1])) := by
  have hi : Um (qs.map inc) := by
    intro q hq
    obtain ⟨q', -, rfl⟩ := List.mem_map.1 hq
    exact ⟨Nat.le_add_left _ _, Nat.le_add_left _ _, rfl⟩
  have h1 := rsStart (F qs ++ [1]) (by have := FU_w qs hq; wt)
  have h2 := rsPass qs hq (1 :: [3, 1, 3, 1]) (by wt)
  have h3 := rsEnd ([3, 1, 3, 1] ++ F (qs.map inc)) 0 (by have := FU_w _ hi; wt)
  rw [F_snoc]
  simp only [mp] at h1 h2 h3 ⊢
  cnorm
  exact h1.trans (h2.trans h3)

/-! ## The lists `(i, i^k)` -/

/-- The pairs `(i, i^k)`, `i = m, …, 1`. -/
def RL : Nat → Nat → List (Nat × Nat × Nat)
  | 0, _ => []
  | m + 1, k => (m + 1, (m + 1) ^ k, 0) :: RL m k

theorem RL_Um : ∀ m k, Um (RL m k)
  | 0, _ => fun _ h => nomatch h
  | m + 1, k => by
    intro q hq
    rcases List.mem_cons.1 hq with rfl | hq
    · exact ⟨Nat.le_add_left _ _, Nat.pow_pos (Nat.succ_pos _), rfl⟩
    · exact RL_Um m k q hq

theorem RL_mul : ∀ m k, (RL m k).map mul = RL m (k + 1)
  | 0, _ => rfl
  | m + 1, k => by
    rw [RL, List.map_cons, RL_mul m k, RL, Nat.pow_succ, Nat.mul_comm]
    rfl

theorem RL_inc : ∀ m k, (RL m k).map inc ++ [(1, 1, 0)] = RL (m + 1) 1
  | 0, _ => rfl
  | m + 1, k => by
    rw [RL, List.map_cons, List.cons_append, RL_inc m k]
    simp [RL, inc]

theorem sumP_RL : ∀ m k, sumP (RL m (k + 1)) = ZC.powSum (m + 1) (k + 1)
  | 0, k => by simp [RL, sumP, ZC.powSum]
  | m + 1, k => by
    rw [RL, sumP, sumP_RL m k]
    show (m + 1) ^ (k + 1) + ZC.powSum (m + 1) (k + 1) = ZC.powSum (m + 1) (k + 1) + (m + 1) ^ (k + 1)
    omega

/-- The multiply pass for `k + 1` begins. -/
def cfg (m k : Nat) : ZC := hdR QErdosMoser.«MU0» [] (F (RL m k) ++ [1])

/-- The compare of the pairs `(i, i^k)`, `i = 1, …, m`. -/
theorem compare (m k : Nat) (hm : 1 ≤ m) :
    (ZC.powSum m (k + 1) < m ^ (k + 1) →
      LL.Reach (hd QErdosMoser.«C0» (F (RL m (k + 1))) [1]) (cfg (m + 1) 1)) ∧
    (m ^ (k + 1) < ZC.powSum m (k + 1) →
      LL.Reach (hd QErdosMoser.«C0» (F (RL m (k + 1))) [1]) (cfg m (k + 1))) ∧
    (ZC.powSum m (k + 1) = m ^ (k + 1) →
      ∃ W, LL.Reach (hd QErdosMoser.«C0» (F (RL m (k + 1))) [1]) (hd QErdosMoser.«SQb» [] W)) := by
  have hrs : LL.Reach (hdR QErdosMoser.«RSa» [] (F (RL m (k + 1)) ++ [1])) (cfg (m + 1) 1) := by
    have := reset _ (RL_Um m (k + 1))
    rwa [RL_inc] at this
  rcases m with _ | _ | m
  · omega
  · -- `m = 1`: `S = 0 < P = 1`
    refine ⟨fun _ => ?_, fun h => absurd h (by simp [ZC.powSum]), fun h => absurd h (by simp [ZC.powSum])⟩
    have h1 := cpOne 1 0 0
    have h2 := lsRun [] (List.replicate 1 3 ++ 1 :: (List.replicate 0 3 ++ 2 :: (List.replicate 0 2 ++ [1, 1])))
      W123.nil (by wt)
    have h3 := lsFinish 1 1 0 1 0 [] (fun _ h => nomatch h) rfl
    have e : RL 1 (k + 1) = [(1, 1, 0)] := by simp [RL]
    rw [e] at hrs ⊢
    simp only [F, mkS, mp] at h1 h2 h3 ⊢
    cnorm
    exact h1.trans (h2.trans (h3.trans hrs))
  · have hq := RL_Um (m + 1) (k + 1)
    have hne : RL (m + 1) (k + 1) ≠ [] := by simp [RL]
    have hT := sumP_RL (m + 1) k
    obtain ⟨i1, i2, i3⟩ := cmpLoop (m + 2) ((m + 2) ^ (k + 1)) _ hq hne _ 0 (Nat.zero_add _) (Nat.zero_le _)
    rw [mkS_zero _ hq, Nat.sub_zero, ← F_cons] at i1 i2 i3
    rw [hT] at i1 i2 i3
    refine ⟨fun h => ?_, fun h => ?_, fun h => i3 h⟩
    · obtain ⟨s, x, y, hxy, h1⟩ := i1 h
      exact h1.trans ((lsFinish _ _ x y s _ hq hxy).trans hrs)
    · obtain ⟨s, x, y, hxy, h1⟩ := i2 h
      exact h1.trans (grFinish _ _ x y s _ hq hxy)

/-- A run of at least one step. -/
def Reach1 (c c' : ZC) : Prop := ∃ n, 0 < n ∧ LL.zrun n c = some c'

theorem Reach1.trans {a b c : ZC} (h1 : Reach1 a b) (h2 : Reach1 b c) : Reach1 a c := by
  obtain ⟨n, hn, e1⟩ := h1
  obtain ⟨m, -, e2⟩ := h2
  exact ⟨n + m, by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

theorem Reach1.of {a b c : ZC} (h1 : LL.Reach a b) (hq : a.q ≠ b.q) (h2 : LL.Reach b c) : Reach1 a c := by
  obtain ⟨n, hn, e1⟩ := reach_pos h1 hq
  obtain ⟨m, e2⟩ := h2
  exact ⟨n + m, by omega, by rw [LTM.zrun_add, e1]; exact e2⟩

/-- One multiply pass and compare. -/
theorem step (m k : Nat) (hm : 1 ≤ m) :
    (ZC.powSum m (k + 1) < m ^ (k + 1) → Reach1 (cfg m k) (cfg (m + 1) 1)) ∧
    (m ^ (k + 1) < ZC.powSum m (k + 1) → Reach1 (cfg m k) (cfg m (k + 1))) ∧
    (ZC.powSum m (k + 1) = m ^ (k + 1) → ∃ W, LL.Reach (cfg m k) (hd QErdosMoser.«SQb» [] W)) := by
  have h1 := mulPass (RL m k) (RL_Um m k) [1] (by wt)
  have h2 := muEnd (F (RL m (k + 1))) 0 (FU_w _ (RL_Um m (k + 1)))
  rw [RL_mul] at h1
  have hA : LL.Reach (cfg m k) (hd QErdosMoser.«C0» (F (RL m (k + 1))) [1]) := h1.trans h2
  have hq : (cfg m k).q ≠ (hd QErdosMoser.«C0» (F (RL m (k + 1))) [1]).q := by
    show QErdosMoser.«MU0» ≠ QErdosMoser.«C0»; decide
  obtain ⟨c1, c2, c3⟩ := compare m k hm
  exact ⟨fun h => Reach1.of hA hq (c1 h), fun h => Reach1.of hA hq (c2 h),
    fun h => (c3 h).imp fun _ h3 => hA.trans h3⟩

/-! ## `S / P` decreases, and `S ≤ P` from `k = (m - 1)² + 2` on -/

theorem powSum_succ_le (m k : Nat) : ∀ n, n ≤ m + 1 → ZC.powSum n (k + 1) ≤ m * ZC.powSum n k := by
  intro n
  induction n with
  | zero => intro _; simp [ZC.powSum]
  | succ n ih =>
    intro hn
    have i1 := ih (by omega)
    have i2 : n ^ k * n ≤ n ^ k * m := Nat.mul_le_mul_left _ (by omega)
    simp only [ZC.powSum, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm m (n ^ k)]
    omega

/-- `S ≤ P` at `k` gives `S < P` at `k + 1`. -/
theorem decr (m k : Nat) (h : ZC.powSum (m + 1) k ≤ (m + 1) ^ k) :
    ZC.powSum (m + 1) (k + 1) < (m + 1) ^ (k + 1) := by
  have i1 := powSum_succ_le m k (m + 1) (Nat.le_refl _)
  have i2 := Nat.mul_le_mul_left m h
  have i3 : 0 < (m + 1) ^ k := Nat.pow_pos (Nat.succ_pos _)
  rw [Nat.pow_succ, Nat.mul_succ, Nat.mul_comm ((m + 1) ^ k) m]
  omega

theorem decr' (m j : Nat) (h : ZC.powSum (m + 1) j ≤ (m + 1) ^ j) : ∀ i,
    ZC.powSum (m + 1) (j + i + 1) < (m + 1) ^ (j + i + 1) := by
  intro i
  induction i with
  | zero => exact decr m j h
  | succ i ih => exact decr m _ (Nat.le_of_lt ih)

/-- Bernoulli: `n^K (n + K) ≤ (n + 1)^K n`. -/
theorem bern (n : Nat) : ∀ K, n ^ K * (n + K) ≤ (n + 1) ^ K * n := by
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    have i2 : n ^ K ≤ (n + 1) ^ K := Nat.pow_le_pow_left (Nat.le_add_right n 1) K
    rw [Nat.pow_succ, Nat.pow_succ]
    generalize n ^ K = A at *
    generalize (n + 1) ^ K = B at *
    have i1 := Nat.mul_le_mul_left n ih
    have i3 := Nat.mul_le_mul_right n i2
    simp only [Nat.mul_add, Nat.mul_one, Nat.mul_comm, Nat.mul_left_comm] at i1 i3 ⊢
    omega

theorem powSum_le (n K : Nat) (hK : 1 ≤ K) : ∀ j, j ≤ n → ZC.powSum (j + 1) K ≤ j * n ^ K := by
  intro j
  induction j with
  | zero => intro _; simp [ZC.powSum, Nat.zero_pow hK]
  | succ j ih =>
    intro hj
    have i1 := ih (by omega)
    have i2 := Nat.pow_le_pow_left hj K
    show ZC.powSum (j + 1) K + (j + 1) ^ K ≤ (j + 1) * n ^ K
    rw [Nat.succ_mul]
    omega

theorem bound (n : Nat) : ZC.powSum (n + 1) (n * n + 2) ≤ (n + 1) ^ (n * n + 2) := by
  have i1 := powSum_le n (n * n + 2) (by omega) n (Nat.le_refl _)
  rcases n with _ | n
  · decide
  · have i2 := bern (n + 1) ((n + 1) * (n + 1) + 2)
    have i3 : (n + 1) ^ ((n + 1) * (n + 1) + 2) * ((n + 1) * (n + 1)) ≤
        (n + 1) ^ ((n + 1) * (n + 1) + 2) * (n + 1 + ((n + 1) * (n + 1) + 2)) :=
      Nat.mul_le_mul_left _ (by omega)
    have i4 : (n + 1) ^ ((n + 1) * (n + 1) + 2) * (n + 1) * (n + 1) ≤
        (n + 1 + 1) ^ ((n + 1) * (n + 1) + 2) * (n + 1) := by
      rw [Nat.mul_assoc]; exact Nat.le_trans i3 i2
    have i5 := Nat.le_of_mul_le_mul_right i4 (Nat.succ_pos n)
    exact Nat.le_trans i1 (by rw [Nat.mul_comm]; exact i5)

/-! ## Each `m` -/

/-- No solution for `m`. -/
def NoSol (m : Nat) : Prop := ∀ k, 2 ≤ k → ZC.powSum m k ≠ m ^ k

/-- Without a solution, `m` is left for `m + 1`. -/
theorem runM (m : Nat) (h : NoSol (m + 1)) : Reach1 (cfg (m + 1) 1) (cfg (m + 2) 1) := by
  have key : ∀ d k, 1 ≤ k → k + d = m * m + 2 →
      (∀ j, 2 ≤ j → j ≤ k → (m + 1) ^ j < ZC.powSum (m + 1) j) →
      Reach1 (cfg (m + 1) k) (cfg (m + 2) 1) := by
    intro d
    induction d with
    | zero =>
      intro k _ hk hj
      have := hj k (by omega) (Nat.le_refl _)
      have := bound m
      rw [Nat.add_zero] at hk
      subst hk
      omega
    | succ d ih =>
      intro k hk1 hk hj
      obtain ⟨s1, s2, -⟩ := step (m + 1) k (by omega)
      rcases Nat.lt_trichotomy (ZC.powSum (m + 1) (k + 1)) ((m + 1) ^ (k + 1)) with hl | he | hg
      · exact s1 hl
      · exact absurd he (h (k + 1) (by omega))
      · refine (s2 hg).trans (ih (k + 1) (by omega) (by omega) fun j hj1 hj2 => ?_)
        rcases Nat.lt_or_eq_of_le hj2 with hj2 | rfl
        · exact hj j hj1 (by omega)
        · exact hg
  exact key (m * m + 1) 1 (Nat.le_refl _) (by omega) fun j h1 h2 => absurd h1 (by omega)

/-- A solution for `m`: the specified halt. -/
theorem haltM (m k0 : Nat) (hk0 : 2 ≤ k0) (he : ZC.powSum (m + 1) k0 = (m + 1) ^ k0) :
    ∃ W, LL.Reach (cfg (m + 1) 1) (hd QErdosMoser.«SQb» [] W) := by
  have above : ∀ j, 2 ≤ j → j < k0 → (m + 1) ^ j < ZC.powSum (m + 1) j := by
    intro j _ hj
    refine Nat.lt_of_not_le fun hle => ?_
    have := decr' m j hle (k0 - j - 1)
    rw [show j + (k0 - j - 1) + 1 = k0 by omega] at this
    omega
  have key : ∀ d k, 1 ≤ k → k + d + 1 = k0 → ∃ W, LL.Reach (cfg (m + 1) k) (hd QErdosMoser.«SQb» [] W) := by
    intro d
    induction d with
    | zero =>
      intro k _ hk
      obtain ⟨-, -, s3⟩ := step (m + 1) k (by omega)
      exact s3 (by rw [show k + 1 = k0 by omega]; exact he)
    | succ d ih =>
      intro k hk1 hk
      obtain ⟨-, s2, -⟩ := step (m + 1) k (by omega)
      obtain ⟨n, -, e⟩ := s2 (above (k + 1) (by omega) (by omega))
      obtain ⟨W, hW⟩ := ih (k + 1) (by omega) (by omega)
      have hR : LL.Reach (cfg (m + 1) k) (cfg (m + 1) (k + 1)) := ⟨n, e⟩
      exact ⟨W, hR.trans hW⟩
  exact key (k0 - 2) 1 (Nat.le_refl _) (by omega)

/-! ## The run -/

theorem init' : LL.Reach ⟨0, blank, blank⟩ (cfg 1 1) := init

/-- Without a solution for `1, …, n`, the machine reaches `m = n + 1`. -/
theorem reachM : ∀ n, (∀ n' < n, NoSol (n' + 1)) → ∃ t, n ≤ t ∧ LL.zconf t = some (cfg (n + 1) 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    obtain ⟨m, hm⟩ := init'
    exact ⟨0 + m, Nat.zero_le _, (zconf_add LL 0 m rfl hm).1⟩
  | succ n ih =>
    intro hns
    obtain ⟨t, ht, h⟩ := ih fun n' hn' => hns n' (by omega)
    obtain ⟨m, hm, e⟩ := runM n (hns n (by omega))
    exact ⟨t + m, by omega, (zconf_add LL t m h e).1⟩

theorem hd_R0 (q : Nat) (R : List Nat) : (hd q [] R).R 0 = 0 := by
  simp [hd, atL, SC.den, dL, Item.den]
  rfl

theorem haltAt (n k0 : Nat) (hk0 : 2 ≤ k0) (he : ZC.powSum (n + 1) k0 = (n + 1) ^ k0)
    (hns : ∀ n' < n, NoSol (n' + 1)) :
    ∃ k c, erdosMoserLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ erdosMoserHalt := by
  obtain ⟨t, -, h⟩ := reachM n hns
  obtain ⟨W, m, hm⟩ := haltM n k0 hk0 he
  obtain ⟨c', hc, hrel⟩ := zconf_rel LL (t + m) _ (zconf_add LL t m h hm).1
  refine ⟨t + m, c', hc, ?_⟩
  have h1 : c'.q = 66 := by rw [hrel.q]; rfl
  have h2 : c'.tape c'.head = 0 := by
    have := hrel.R 0
    simp at this
    rw [this]
    exact hd_R0 _ W
  rw [h1, h2]
  simp [erdosMoserHalt]

theorem haltOf : ∀ n, (∃ r ≤ n, ∃ k, 2 ≤ k ∧ ZC.powSum (r + 1) k = (r + 1) ^ k) →
    ∃ k c, erdosMoserLogic.conf k = some c ∧ (c.q, c.tape c.head) ∈ erdosMoserHalt := by
  intro n
  induction n with
  | zero =>
    rintro ⟨r, hr, k, hk, he⟩
    obtain rfl : r = 0 := by omega
    exact haltAt 0 k hk he fun r' h => absurd h (Nat.not_lt_zero _)
  | succ n ih =>
    rintro ⟨r, hr, k, hk, he⟩
    by_cases h : ∃ r' ≤ n, ∃ k, 2 ≤ k ∧ ZC.powSum (r' + 1) k = (r' + 1) ^ k
    · exact ih h
    · have hr' : r = n + 1 := by
        refine Nat.le_antisymm hr (Nat.not_lt.1 fun hlt => h ⟨r, by omega, k, hk, he⟩)
      subst hr'
      exact haltAt (n + 1) k hk he fun r' hr' k' hk' he' => h ⟨r', by omega, k', hk', he'⟩

end ZP.EM

/-- The Erdős–Moser machine halts iff `1^k + ⋯ + (m - 1)^k = m^k` for some `m ≥ 1`, `k ≥ 2`. -/
theorem ZC.erdosMoserHalts_iff : ZC.Halts ZC.erdosMoserMachine ↔ ¬ ZC.ErdosMoser := by
  refine ZP.erdosMoser_halts_iff ZC.ErdosMoser (fun hE k => ?_) (fun hE => ?_)
  · obtain ⟨k', hk, h⟩ := ZP.EM.reachM k fun n _ j hj => hE (n + 1) j (Nat.succ_pos _) hj
    obtain ⟨y, hy⟩ := ZP.Cry.zconf_pre' _ k (k' - k) _ (by rw [Nat.add_sub_cancel' hk]; exact h)
    obtain ⟨c, hc, -⟩ := ZP.zconf_rel _ k y hy
    exact ⟨c, hc⟩
  · have : ∃ r k, 2 ≤ k ∧ ZC.powSum (r + 1) k = (r + 1) ^ k := Classical.byContradiction fun h =>
      hE fun m k hm hk he => h ⟨m - 1, k, hk, by rw [Nat.sub_add_cancel hm]; exact he⟩
    obtain ⟨r, k, hk, he⟩ := this
    exact ZP.EM.haltOf r ⟨r, Nat.le_refl _, k, hk, he⟩
