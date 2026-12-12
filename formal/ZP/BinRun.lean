module

public import ZP.TwinTM
public import ZP.GenStep

@[expose] public section

/-!
# Runs of a two-symbol table, for any machine

`ZP/TwinRound.lean` and `ZP/MainTwin.lean` with the machine as a parameter: reachability
(`Rn`, `Rp`), single steps (`tR`, `tL`, `zL`), scanners (`scanR`, `scanL`), segments that visit
the beep state at most once (`TSeg`), and the passage from a sequence of segments to `MacroSimB`
(`quasihalts_of_segs`). Used by the hand-designed cryptids (`ZP/Cryptid/`).
-/

namespace ZP
namespace BR

variable (M : TM)

/-- Reachability by a run that never steps from the beep state. -/
def Rn (z z' : BZ) : Prop := ∃ n, M.zrun n z = some z'
def Rp (z z' : BZ) : Prop := ∃ n, 0 < n ∧ M.zrun n z = some z'

variable {M}

theorem Rn.refl (z : BZ) : Rn M z z := ⟨0, rfl⟩

theorem Rn.tr {a b c : BZ} (h1 : Rn M a b) (h2 : Rn M b c) : Rn M a c := by
  obtain ⟨n, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by rw [TM.zrun_add, hn]; exact hm⟩

theorem Rp.trans {a b c : BZ} (h1 : Rp M a b) (h2 : Rn M b c) : Rp M a c := by
  obtain ⟨n, hn0, hn⟩ := h1
  obtain ⟨m, hm⟩ := h2
  exact ⟨n + m, by omega, by rw [TM.zrun_add, hn]; exact hm⟩

theorem Rp.rn {a b : BZ} (h : Rp M a b) : Rn M a b := by
  obtain ⟨n, -, hn⟩ := h
  exact ⟨n, hn⟩

theorem Rn.congr {a b a' b' : BZ} (h : Rn M a b) (ha : a = a') (hb : b = b') : Rn M a' b' :=
  ha ▸ hb ▸ h

theorem Rp.congr {a b a' b' : BZ} (h : Rp M a b) (ha : a = a') (hb : b = b') : Rp M a' b' :=
  ha ▸ hb ▸ h

theorem Rp.tr' {a b c : BZ} (h1 : Rp M a b) (h2 : Rn M b c) : Rn M a c := (Rp.trans h1 h2).rn

theorem tR {q q' : Nat} {b w : Bool} (L R : BS) (hq : q ≠ M.beep)
    (h : M.act q b = some (q', w.toNat, 1)) :
    Rp M ⟨q, L, bcons b R⟩ ⟨q', bcons w L, R⟩ := by
  refine ⟨1, by omega, ?_⟩
  show (if q = M.beep then none else (M.zstep ⟨q, L, bcons b R⟩).bind (M.zrun 0)) = _
  rw [ite_eq_right hq]
  unfold TM.zstep
  show (match M.act q b with | none => none | some (q', w, r) => if r = 1 then _ else _).bind _ = _
  rw [h]
  cases w <;> rfl

/-- Step from any state (also the beep state), moving left. -/
theorem zL {q q' : Nat} {b w : Bool} (a : Bool) (L R : BS)
    (h : M.act q b = some (q', w.toNat, 0)) :
    M.zstep ⟨q, bcons a L, bcons b R⟩ = some ⟨q', L, bcons a (bcons w R)⟩ := by
  unfold TM.zstep
  show (match M.act q b with | none => none | some (q', w, r) => if r = 1 then _ else _) = _
  rw [h]
  cases w <;> rfl

theorem tL {q q' : Nat} {b w : Bool} (a : Bool) (L R : BS) (hq : q ≠ M.beep)
    (h : M.act q b = some (q', w.toNat, 0)) :
    Rp M ⟨q, bcons a L, bcons b R⟩ ⟨q', L, bcons a (bcons w R)⟩ := by
  refine ⟨1, by omega, ?_⟩
  show (if q = M.beep then none else (M.zstep ⟨q, bcons a L, bcons b R⟩).bind (M.zrun 0)) = _
  rw [ite_eq_right hq, zL a L R h]
  rfl

theorem scanR {q : Nat} (hq : q ≠ M.beep) (h : M.act q true = some (q, 1, 1)) :
    ∀ (n : Nat) (L R : BS), Rn M ⟨q, L, bo n R⟩ ⟨q, bo n L, R⟩ := by
  intro n
  induction n with
  | zero => intro L R; exact Rn.refl _
  | succ n ih =>
    intro L R
    have h1 := tR (b := true) (w := true) L (bo n R) hq h
    have h2 := ih (bcons true L) R
    rw [bo_succ'] at h2
    exact h1.tr' h2

theorem scanL {q : Nat} (hq : q ≠ M.beep) (h : M.act q true = some (q, 1, 0)) :
    ∀ (n : Nat) (L R : BS), Rn M ⟨q, bo n L, bcons true R⟩ ⟨q, L, bcons true (bo n R)⟩ := by
  intro n
  induction n with
  | zero => intro L R; exact Rn.refl _
  | succ n ih =>
    intro L R
    have h1 := tL (b := true) (w := true) true (bo n L) R hq h
    have h2 := ih L (bcons true R)
    rw [bo_succ'] at h2
    exact h1.tr' h2

theorem bo_add (a b : Nat) (s : BS) : bo a (bo b s) = bo (a + b) s := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [bo_succ, ih, show a + 1 + b = (a + b) + 1 by omega, bo_succ]

theorem bo_blank (n : Nat) : bo n bblank = bo n (bcons false bblank) := by rw [bblank_cons]

/-! ## Segments with at most one beep -/

/-- A run of `n` steps from `z` to `z'`. It visits the beep state iff `b`, and then once. -/
def TSeg (M : TM) (z : BZ) (n : Nat) (z' : BZ) (b : Prop) : Prop :=
  (¬ b → M.zrun n z = some z') ∧
  (b → ∃ a c1 c2, a < n ∧ M.zrun a z = some c1 ∧ c1.q = M.beep ∧
      M.zstep c1 = some c2 ∧ M.zrun (n - a - 1) c2 = some z')

theorem TSeg.congr {z z' : BZ} {n : Nat} {b b' : Prop} (h : TSeg M z n z' b) (hb : b ↔ b') :
    TSeg M z n z' b' := ⟨fun hn => h.1 (fun x => hn (hb.1 x)), fun x => h.2 (hb.2 x)⟩

theorem TSeg.pre {z z1 z' : BZ} {n0 n : Nat} {b : Prop} (h0 : M.zrun n0 z = some z1)
    (h : TSeg M z1 n z' b) : TSeg M z (n0 + n) z' b := by
  refine ⟨fun hn => ?_, fun hb => ?_⟩
  · rw [TM.zrun_add, h0]
    exact h.1 hn
  · obtain ⟨a, c1, c2, ha, h1, h2, h3, h4⟩ := h.2 hb
    refine ⟨n0 + a, c1, c2, by omega, ?_, h2, h3, ?_⟩
    · rw [TM.zrun_add, h0]
      exact h1
    · rw [show n0 + n - (n0 + a) - 1 = n - a - 1 by omega]
      exact h4

theorem TSeg.of_run {z z' : BZ} {n : Nat} (h : M.zrun n z = some z') :
    TSeg M z n z' False := ⟨fun _ => h, fun hb => hb.elim⟩

/-- A beep: `n1` steps to the beep state, one step from it, then `n2` steps. -/
theorem TSeg.of_beep {z c1 c2 z' : BZ} {n1 n2 : Nat} (h1 : M.zrun n1 z = some c1)
    (hb : c1.q = M.beep) (h2 : M.zstep c1 = some c2) (h3 : M.zrun n2 c2 = some z') :
    TSeg M z (n1 + 1 + n2) z' True := by
  refine ⟨fun hn => (hn trivial).elim, fun _ => ⟨n1, c1, c2, by omega, h1, hb, h2, ?_⟩⟩
  rw [show n1 + 1 + n2 - n1 - 1 = n2 by omega]
  exact h3

/-! ## From segments to `MacroSimB` -/

section Macro

variable (lay : Nat → BZ) (bad : Nat → Prop)
  (hstep : ∀ n, ∃ pl, 0 < pl ∧ TSeg M (lay n) pl (lay (n + 1)) (bad n))
  (h0 : ∃ k0, M.zconf k0 = some (lay 0))

noncomputable def segLen (k : Nat) : Nat := Classical.choose (hstep k)

theorem segLen_spec (k : Nat) :
    0 < segLen lay bad hstep k ∧ TSeg M (lay k) (segLen lay bad hstep k) (lay (k + 1)) (bad k) :=
  Classical.choose_spec (hstep k)

noncomputable def segTime : Nat → Nat
  | 0 => Classical.choose h0
  | n + 1 => segTime n + segLen lay bad hstep n

theorem segTime_lay (n : Nat) : M.zconf (segTime lay bad hstep h0 n) = some (lay n) := by
  induction n with
  | zero => exact Classical.choose_spec h0
  | succ n ih =>
    have hs := (segLen_spec lay bad hstep n).2
    show M.zconf (segTime lay bad hstep h0 n + segLen lay bad hstep n) = some (lay (n + 1))
    by_cases hc : bad n
    · obtain ⟨a, c1, c2, ha, h1, -, h2, h3⟩ := hs.2 hc
      have e1 := (bzconf_add M _ _ ih h1).1
      have e2 := bzconf_step M e1 h2
      have e3 := (bzconf_add M _ _ e2 h3).1
      rw [show segTime lay bad hstep h0 n + a + 1 + (segLen lay bad hstep n - a - 1) =
        segTime lay bad hstep h0 n + segLen lay bad hstep n by omega] at e3
      exact e3
    · exact (bzconf_add M _ _ ih (hs.1 hc)).1

theorem seg_interval (n j : Nat) (hj : j < segLen lay bad hstep n) :
    ∃ y, M.zconf (segTime lay bad hstep h0 n + j) = some y ∧ (y.q = M.beep → bad n) := by
  have hs := (segLen_spec lay bad hstep n).2
  have ih := segTime_lay lay bad hstep h0 n
  by_cases hc : bad n
  · obtain ⟨a, c1, c2, ha, h1, -, h2, h3⟩ := hs.2 hc
    obtain ⟨e1, m1⟩ := bzconf_add M _ _ ih h1
    have e2 := bzconf_step M e1 h2
    obtain ⟨-, m3⟩ := bzconf_add M _ _ e2 h3
    by_cases hja : j < a
    · obtain ⟨y, hy, -⟩ := m1 j hja
      exact ⟨y, hy, fun _ => hc⟩
    · by_cases hja' : j = a
      · subst hja'
        exact ⟨c1, e1, fun _ => hc⟩
      · obtain ⟨y, hy, -⟩ := m3 (j - a - 1) (by omega)
        rw [show segTime lay bad hstep h0 n + a + 1 + (j - a - 1) =
          segTime lay bad hstep h0 n + j by omega] at hy
        exact ⟨y, hy, fun _ => hc⟩
  · obtain ⟨-, h2⟩ := bzconf_add M _ _ ih (hs.1 hc)
    obtain ⟨y, hy, hyq⟩ := h2 j hj
    exact ⟨y, hy, fun h => absurd h hyq⟩

theorem seg_beep_in (n : Nat) (hc : bad n) :
    ∃ j, j < segLen lay bad hstep n ∧ ∃ y,
      M.zconf (segTime lay bad hstep h0 n + j) = some y ∧ y.q = M.beep := by
  obtain ⟨a, c1, c2, ha, h1, hb, -, -⟩ := (segLen_spec lay bad hstep n).2.2 hc
  exact ⟨a, ha, c1, (bzconf_add M _ _ (segTime_lay lay bad hstep h0 n) h1).1, hb⟩

noncomputable def segMacroSim : MacroSimB bad M where
  time := segTime lay bad hstep h0
  mono n := by
    have := (segLen_spec lay bad hstep n).1
    show segTime lay bad hstep h0 n < segTime lay bad hstep h0 n + segLen lay bad hstep n
    omega
  beeps n := by
    have e : segTime lay bad hstep h0 (n + 1) =
      segTime lay bad hstep h0 n + segLen lay bad hstep n := rfl
    constructor
    · rintro ⟨k, h1, h2, c, hc, hq⟩
      obtain ⟨y, hy, himp⟩ := seg_interval lay bad hstep h0 n (k - segTime lay bad hstep h0 n)
        (by omega)
      rw [show segTime lay bad hstep h0 n + (k - segTime lay bad hstep h0 n) = k by omega] at hy
      obtain ⟨c', hc', hr⟩ := bzconf_rel M k y hy
      rw [hc] at hc'
      cases hc'
      apply himp
      rw [← hr.q]
      exact hq
    · intro hc
      obtain ⟨j, hj, y, hy, hyq⟩ := seg_beep_in lay bad hstep h0 n hc
      obtain ⟨c, hc', hr⟩ := bzconf_rel M _ y hy
      refine ⟨segTime lay bad hstep h0 n + j, by omega, by omega, c, hc', ?_⟩
      rw [hr.q]
      exact hyq

end Macro

/-- A machine that runs through the layouts `lay 0, lay 1, …`, beeping (once) between `lay n`
and `lay (n + 1)` iff `bad n`, quasihalts iff `bad` holds only finitely often. -/
theorem quasihalts_of_segs (lay : Nat → BZ) (bad : Nat → Prop)
    (hstep : ∀ n, ∃ pl, 0 < pl ∧ TSeg M (lay n) pl (lay (n + 1)) (bad n))
    (h0 : ∃ k0, M.zconf k0 = some (lay 0)) : Quasihalts M ↔ ∃ N, ∀ n, N ≤ n → ¬ bad n :=
  quasihalts_iff_of_macroSimB (segMacroSim lay bad hstep h0)


end BR
end ZP
