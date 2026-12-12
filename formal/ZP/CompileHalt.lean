module

public import ZP.Compile

@[expose] public section

/-!
# Compiled halting machines

`ZP/Compile.lean` proves that a certified table simulates its logical machine gadget by gadget.
Here a logical machine that halts on purpose (a *specified halt*: an undefined logical transition
the design is meant to stop at) is matched by a table that halts: the certificate lists those
`(state, symbol)` pairs, and for each the table, entered as the gadget would be, halts inside the
six-cell window within a bounded number of steps (`checkHalt`, evaluated by the kernel).

`halts_iff`: if the logical machine runs forever exactly when `P` holds, and otherwise reaches a
specified halt, then the table halts iff `¬ P`.
-/

namespace ZP

/-- `M` halts when started on the blank tape (`ZC.Halts`, for `ZP.TM`). -/
def Halts (M : TM) : Prop := ∃ k, M.conf k = none

/-- At most `k` window steps, the last of which finds no transition (the machine halts). -/
def wHalt (M : TM) : Nat → WC → Bool
  | 0, _ => false
  | k + 1, s =>
    match M.act s.st (s.win s.pos) with
    | none => true
    | some _ =>
      match wStep M s with
      | none => false
      | some s1 => wHalt M k s1

theorem TM.step_none_of_act {M : TM} {c : Conf} (h : M.act c.q (c.tape c.head) = none) :
    M.step c = none := by
  rw [TM.step_eq, h]
  rfl

theorem wHalt_sound (M : TM) (base : Int) (T0 : Int → Bool) :
    ∀ (k : Nat) (c : Conf) (s : WC), WRel base T0 c s → wHalt M k s = true →
      ∃ j, M.exec j c = none := by
  intro k
  induction k with
  | zero =>
    intro c s _ h
    simp [wHalt] at h
  | succ k ih =>
    intro c s hr h
    have hread : c.tape c.head = s.win s.pos := by
      rw [hr.tape c.head, winTape_in (by have := hr.head; have := hr.lo; omega)
        (by have := hr.head; have := hr.hi; omega), show c.head - base = s.pos by
          have := hr.head; omega]
    have h' : (match M.act s.st (s.win s.pos) with
      | none => true
      | some _ => match wStep M s with
        | none => false
        | some s1 => wHalt M k s1) = true := h
    cases ha : M.act s.st (s.win s.pos) with
    | none =>
      refine ⟨1, ?_⟩
      show (M.step c).bind (M.exec 0) = none
      rw [TM.step_none_of_act (by rw [hr.q, hread]; exact ha)]
      rfl
    | some a =>
      rw [ha] at h'
      cases hw : wStep M s with
      | none =>
        rw [hw] at h'
        simp at h'
      | some s1 =>
        rw [hw] at h'
        obtain ⟨c1, hc1, hr1⟩ := wStep_sound hr hw
        obtain ⟨j, hj⟩ := ih c1 s1 hr1 h'
        refine ⟨j + 1, ?_⟩
        show (M.step c).bind (M.exec j) = none
        rw [hc1]
        exact hj

theorem TM.conf_none_mono (M : TM) {a b : Nat} (hab : a ≤ b) (h : M.conf a = none) :
    M.conf b = none := by
  rw [show b = a + (b - a) by omega, TM.conf_add, h]
  rfl

namespace Cert

variable (K : Cert)

/-- Entered as the gadget of `(q, s)` would be, with any neighbours, the table halts within
`cGlen K q s` steps (for a specified halt the certificate stores that bound as the gadget
length). -/
def checkHalt (q s : Nat) : Bool :=
  allB fun a => allB fun b => allB fun e => allB fun f =>
    wHalt K.T (cGlen K q s) (initWC K q s a b e f)

variable {K} (hK : K.OK)
include hK

omit hK in
theorem halt_of_enc {c : LConf} {d : Conf} (henc : Enc K c d)
    (hh : checkHalt K c.q (c.tape c.head) = true) : ∃ j, K.T.exec j d = none := by
  have hk : wHalt K.T (cGlen K c.q (c.tape c.head)) (initWC K c.q (c.tape c.head)
      (d.tape (2 * c.head - 2)) (d.tape (2 * c.head - 1))
      (d.tape (2 * c.head + 2)) (d.tape (2 * c.head + 3))) = true :=
    allB_spec (allB_spec (allB_spec (allB_spec hh _) _) _) _
  have hinit : WRel (2 * c.head - 2) d.tape d (initWC K c.q (c.tape c.head)
      (d.tape (2 * c.head - 2)) (d.tape (2 * c.head - 1))
      (d.tape (2 * c.head + 2)) (d.tape (2 * c.head + 3))) := by
    refine ⟨henc.q, ?_, ?_, ?_, ?_⟩
    · show d.head = 2 * c.head - 2 + (2 + cSide K c.q)
      rw [henc.head]
      omega
    · show 0 ≤ 2 + cSide K c.q
      have := cSide_nonneg K c.q
      omega
    · show 2 + cSide K c.q < 6
      have := cSide_le K c.q
      omega
    · intro j
      show d.tape j = winTape (2 * c.head - 2) d.tape (mkWin (d.tape (2 * c.head - 2))
        (d.tape (2 * c.head - 1)) (c.tape c.head) (d.tape (2 * c.head + 2))
        (d.tape (2 * c.head + 3))) j
      by_cases hj : 2 * c.head - 2 ≤ j ∧ j < 2 * c.head - 2 + 6
      · rw [winTape_in hj.1 hj.2]
        have : j - (2 * c.head - 2) = 0 ∨ j - (2 * c.head - 2) = 1 ∨
            j - (2 * c.head - 2) = 2 ∨ j - (2 * c.head - 2) = 3 ∨
            j - (2 * c.head - 2) = 4 ∨ j - (2 * c.head - 2) = 5 := by omega
        rcases this with h | h | h | h | h | h
        · rw [h, mkWin_0, show j = 2 * c.head - 2 by omega]
        · rw [h, mkWin_1, show j = 2 * c.head - 1 by omega]
        · rw [h, mkWin_2, show j = 2 * c.head by omega]
          exact henc.hi c.head
        · rw [h, mkWin_3, show j = 2 * c.head + 1 by omega]
          exact henc.lo c.head
        · rw [h, mkWin_4, show j = 2 * c.head + 2 by omega]
        · rw [h, mkWin_5, show j = 2 * c.head + 3 by omega]
      · rw [winTape_out hj]
  exact wHalt_sound K.T _ _ _ d _ hinit hk

theorem htime_ge (hT : ∀ k, ∃ c, K.L.conf k = some c) (k : Nat) : k ≤ htime K k := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    have := htime_succ K hK hT k
    omega

/-- The table halts iff the logical machine reaches a specified halt; stated for a property `P`
that keeps the logical machine running. -/
theorem halts_iff (P : Prop) (H : List (Nat × Nat))
    (hH : ∀ p ∈ H, checkHalt K p.1 p.2 = true)
    (hrun : P → ∀ k, ∃ c, K.L.conf k = some c)
    (hhalt : ¬ P → ∃ k c, K.L.conf k = some c ∧ (c.q, c.tape c.head) ∈ H) :
    Halts K.T ↔ ¬ P := by
  constructor
  · rintro ⟨k, hk⟩ hP
    have hT := hrun hP
    obtain ⟨c, hc⟩ := hT k
    obtain ⟨d, hd, -⟩ := sim1 K hK k c hc
    have := TM.conf_none_mono K.T (htime_ge hK hT k) hk
    rw [hd] at this
    cases this
  · intro hP
    obtain ⟨k, c, hc, hmem⟩ := hhalt hP
    obtain ⟨d, hd, he⟩ := sim1 K hK k c hc
    obtain ⟨j, hj⟩ := halt_of_enc he (hH _ hmem)
    refine ⟨htime K k + j, ?_⟩
    rw [TM.conf_add, hd]
    exact hj

end Cert

end ZP
