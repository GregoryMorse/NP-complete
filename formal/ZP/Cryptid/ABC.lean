module

public import ZP.Cryptid.ABCRun
public import ZP.Cryptid.Boop
public import ZP.Cryptid.CertABC

@[expose] public section

/-!
# abc: the machine pseudoquasihalts iff the abc conjecture fails

The logical run of `abcLogic` from the blank tape is `start` and then the rounds of `round`, one per
composition `pp n`; a round boops at most once, with the output `Out` of its composition
(`ABCRun.lean`). `rounds_recur` turns this into "some output recurs forever", which is `¬ ABC` by
`abc_iff`. The two certificates `abcCert` (beep) and `abcCertB` (boop) carry the beeps and the
boops of the logical run to the table at the same host times (`Cert.event`, `recur_iff`).
-/

namespace ZP.AB

open ZP.Cry ZP.SM

/-! ## Rounds as step counts -/

/-- Whether the run from `c` is in the boop state after `j` steps. -/
def boz (c : ZC) (j : Nat) : Bool :=
  match zall LL c j with
  | some y => y.q == abcLogicB.beep
  | none => false

theorem boz_of {c y : ZC} {j : Nat} (h : zall LL c j = some y) : boz c j = (y.q == abcLogicB.beep) := by
  unfold boz; rw [h]

theorem evz_of {c y : ZC} {j : Nat} (h : zall LL c j = some y) : evz c j = (y.q == abcLogic.beep) := by
  unfold evz; rw [h]

theorem boz_add {c c' : ZC} {m : Nat} (h : zall LL c m = some c') (j : Nat) :
    boz c (m + j) = boz c' j := by
  unfold boz; rw [zall_add, h]; rfl

theorem cntI_evz {c c' : ZC} {m : Nat} (h : zall LL c m = some c') :
    ∀ n, cntI (evz c) m n = cntz c' n
  | 0 => rfl
  | n + 1 => by rw [cntI_succ, cntz_succ, cntI_evz h n, evz_add h]

theorem beq_ff {a b : Nat} (h : a ≠ b) : (a == b) = false :=
  Bool.eq_false_iff.2 fun e => h (beq_iff_eq.1 e)

/-- A round from `c` to `c'` of `len ≥ 1` steps: with output `none` it neither beeps nor boops;
with `some v` it boops once, after `b` steps, beeping `v` times before and never after. -/
structure Rnd (c c' : ZC) (o : Option Nat) (len b : Nat) : Prop where
  pos : 1 ≤ len
  e : zall LL c len = some c'
  tot : ∀ j, j < len → ∃ y, zall LL c j = some y
  hn : o = none → ∀ j, j < len → boz c j = false ∧ evz c j = false
  hs : ∀ v, o = some v → b < len ∧ boz c b = true ∧ (∀ j, j < len → j ≠ b → boz c j = false) ∧
    (∀ j, b ≤ j → j < len → evz c j = false) ∧ cntz c b = v

theorem rnd_of {c c' : ZC} : ∀ {o}, RR c c' o → ∃ len b, Rnd c c' o len b
  | none, ⟨n, hn, e, f⟩ => ⟨n, 0, {
      pos := hn, e := e
      tot := fun j hj => (f j hj).imp fun _ h => h.1
      hn := fun _ j hj => by
        obtain ⟨y, hy, q1, q2⟩ := f j hj
        rw [boz_of hy, evz_of hy]; exact ⟨beq_ff q2, beq_ff q1⟩
      hs := fun _ h => by cases h }⟩
  | some v, ⟨bp, bp', ⟨n1, e1, f1, g1⟩, hq, hz, ⟨n2, e2, f2⟩⟩ => by
    have e1' : zall LL c (n1 + 1) = some bp' := by
      show (zall LL c n1).bind LL.zstep = _; rw [e1]; exact hz
    have late : ∀ j, n1 < j → j < n1 + 1 + n2 →
        ∃ y, zall LL c j = some y ∧ y.q ≠ abcLogic.beep ∧ y.q ≠ abcLogicB.beep := by
      intro j h1 h2
      obtain ⟨y, hy, q⟩ := f2 (j - (n1 + 1)) (by omega)
      exact ⟨y, by rw [show j = n1 + 1 + (j - (n1 + 1)) by omega, zall_add, e1']; exact hy, q⟩
    refine ⟨n1 + 1 + n2, n1, {
      pos := by omega
      e := by rw [zall_add, e1']; exact e2
      tot := fun j hj => ?_
      hn := fun h => by cases h
      hs := fun w hw => ?_ }⟩
    · rcases Nat.lt_trichotomy j n1 with l | l | l
      · exact (f1 j l).imp fun _ h => h.1
      · exact ⟨bp, by rw [l]; exact e1⟩
      · exact (late j l hj).imp fun _ h => h.1
    · cases hw
      refine ⟨by omega, by rw [boz_of e1, hq]; rfl, fun j hj hne => ?_, fun j h1 h2 => ?_, g1⟩
      · rcases Nat.lt_or_ge j n1 with l | l
        · obtain ⟨y, hy, q⟩ := f1 j l; rw [boz_of hy]; exact beq_ff q
        · obtain ⟨y, hy, -, q⟩ := late j (by omega) hj; rw [boz_of hy]; exact beq_ff q
      · rcases Nat.eq_or_lt_of_le h1 with l | l
        · rw [← l, evz_of e1, hq]; rfl
        · obtain ⟨y, hy, q, -⟩ := late j l h2; rw [evz_of hy]; exact beq_ff q

/-- The `n`-th round starts here. -/
def lyr (n : Nat) : ZC := lay (pp n).1 (pp n).2

theorem rnd (n : Nat) : ∃ t : Option Nat × Nat × Nat,
    Out (pp n).1 (pp n).2 t.1 ∧ Rnd (lyr n) (lyr (n + 1)) t.1 t.2.1 t.2.2 := by
  obtain ⟨h1, h2⟩ := pp_pos n
  obtain ⟨o, ho, hr⟩ := round ((pp n).1 - 1) ((pp n).2 - 1)
  rw [Nat.sub_add_cancel h1, Nat.sub_add_cancel h2] at ho hr
  obtain ⟨len, b, h⟩ := rnd_of hr
  exact ⟨(o, len, b), ho, h⟩

def tacc (t0 : Nat) (g : Nat → Nat) : Nat → Nat
  | 0 => t0
  | n + 1 => tacc t0 g n + g n

/-- The blank tape in state `0`. -/
abbrev cI : ZC := hdR QABC.«I0» [] []

theorem cI_eq : cI = ⟨0, blank, blank⟩ := by show hdR _ [] [] = _; rw [hdR_eq]; rfl

/-- The logical run never stops, and some boop-to-boop beep count recurs forever iff abc fails. -/
theorem logic : (∀ t, ∃ y, zall LL cI t = some y) ∧ (Recur (boz cI) (evz cI) ↔ ¬ ZC.ABC) := by
  obtain ⟨f, hf⟩ : ∃ f : Nat → Option Nat × Nat × Nat, ∀ n, Out (pp n).1 (pp n).2 (f n).1 ∧
      Rnd (lyr n) (lyr (n + 1)) (f n).1 (f n).2.1 (f n).2.2 :=
    ⟨fun n => Classical.choose (rnd n), fun n => Classical.choose_spec (rnd n)⟩
  obtain ⟨t0, e0, f0⟩ := QR.of_R2 start
  obtain ⟨τ, hτ0, hτs⟩ : ∃ τ : Nat → Nat, τ 0 = t0 ∧ ∀ n, τ (n + 1) = τ n + (f n).2.1 :=
    ⟨tacc t0 fun n => (f n).2.1, rfl, fun _ => rfl⟩
  have hpos : ∀ n, zall LL cI (τ n) = some (lyr n) := by
    intro n
    induction n with
    | zero => rw [hτ0]; exact e0
    | succ n ih => rw [hτs, zall_add, ih]; exact (hf n).2.e
  have hmono : ∀ n, τ n < τ (n + 1) := fun n => by have := (hf n).2.pos; rw [hτs]; omega
  have cover : ∀ t, τ 0 ≤ t → ∃ n, τ n ≤ t ∧ t < τ (n + 1) := by
    intro t ht
    have : ∀ k, t < τ k → ∃ n, τ n ≤ t ∧ t < τ (n + 1) := by
      intro k
      induction k with
      | zero => intro h; omega
      | succ k ih => exact fun h => (Nat.lt_or_ge t (τ k)).elim ih fun l => ⟨k, l, h⟩
    exact this (t + 1) (by have := h_ge τ hmono (t + 1); omega)
  refine ⟨fun t => ?_, ?_⟩
  · rcases Nat.lt_or_ge t (τ 0) with l | l
    · exact (f0 t (by omega)).imp fun _ h => h.1
    obtain ⟨n, h1, h2⟩ := cover t l
    obtain ⟨y, hy⟩ := (hf n).2.tot (t - τ n) (by rw [hτs] at h2; omega)
    exact ⟨y, by rw [show t = τ n + (t - τ n) by omega, zall_add, hpos]; exact hy⟩
  refine (rounds_recur τ (fun n => τ n + (f n).2.2) (fun n => (f n).1) hmono ?_ ?_ ?_).trans
    (abc_iff (fun n => (f n).1) fun n => (hf n).1).symm
  · intro t ht
    obtain ⟨y, hy, -, q⟩ := f0 t (by omega)
    rw [boz_of hy]; exact beq_ff q
  · intro n e t h1 h2
    have := (hf n).2.hn e (t - τ n) (by rw [hτs] at h2; omega)
    rw [show t = τ n + (t - τ n) by omega, boz_add (hpos n), evz_add (hpos n)]; exact this
  · intro n v e
    obtain ⟨b1, b2, b3, b4, b5⟩ := (hf n).2.hs v e
    have := hτs n
    refine ⟨by omega, by omega, by rw [boz_add (hpos n)]; exact b2, fun t h1 h2 h3 => ?_,
      fun t h1 h2 => ?_, ?_⟩
    · rw [show t = τ n + (t - τ n) by omega, boz_add (hpos n)]; exact b3 _ (by omega) (by omega)
    · rw [show t = τ n + (t - τ n) by omega, evz_add (hpos n)]; exact b4 _ (by omega) (by omega)
    · rw [show τ n + (f n).2.2 - τ n = (f n).2.2 by omega, cntI_evz (hpos n)]; exact b5

/-! ## To the logical and the host machines -/

theorem lconf (m : Nat) : ∃ c y, abcLogic.conf m = some c ∧ zall LL cI m = some y ∧ c.q = y.q := by
  obtain ⟨y, hy⟩ := logic.1 m
  have hz : LL.zconf m = some y := by
    have := zconf_zall LL 0 m
    rw [Nat.zero_add] at this
    rw [this, ← hy, cI_eq]; rfl
  obtain ⟨c, hc, hr⟩ := zconf_rel LL m y hz
  exact ⟨c, y, hc, hy, hr.q⟩

theorem confB : ∀ m, abcLogicB.conf m = abcLogic.conf m
  | 0 => rfl
  | m + 1 => by
    show (abcLogicB.conf m).bind abcLogicB.step = (abcLogic.conf m).bind abcLogic.step
    rw [confB m]; rfl

theorem evL (m : Nat) : (∃ c, abcLogic.conf m = some c ∧ c.q = abcLogic.beep) ↔ evz cI m = true := by
  obtain ⟨c, y, hc, hy, hq⟩ := lconf m
  rw [evz_of hy, beq_iff_eq, ← hq]
  exact ⟨fun ⟨c', h, h'⟩ => by rw [hc] at h; cases h; exact h', fun h => ⟨c, hc, h⟩⟩

theorem boL (m : Nat) : (∃ c, abcLogicB.conf m = some c ∧ c.q = abcLogicB.beep) ↔ boz cI m = true := by
  obtain ⟨c, y, hc, hy, hq⟩ := lconf m
  rw [boz_of hy, beq_iff_eq, ← hq, confB]
  exact ⟨fun ⟨c', h, h'⟩ => by rw [hc] at h; cases h; exact h', fun h => ⟨c, hc, h⟩⟩

theorem tconf (t : List (Nat × Nat)) (b b' : Nat) : ∀ k, (⟨t, b⟩ : ZP.TM).conf k = (⟨t, b'⟩ : ZP.TM).conf k
  | 0 => rfl
  | k + 1 => by
    show (ZP.TM.conf _ k).bind (ZP.TM.step _) = (ZP.TM.conf _ k).bind (ZP.TM.step _)
    rw [tconf t b b' k]; rfl

theorem htimeB : ∀ m, Cert.htime abcCertB m = Cert.htime abcCert m
  | 0 => rfl
  | m + 1 => by
    show Cert.htime abcCertB m + Cert.glenO abcCertB (abcLogicB.conf m) =
      Cert.htime abcCert m + Cert.glenO abcCert (abcLogic.conf m)
    rw [htimeB m, confB]
    cases abcLogic.conf m <;> rfl

theorem st_eq (k : Nat) : ZC.abcMachine.stateAt k = (abcCert.T.conf k).map (·.q) := by
  show (ZC.abcMachine.conf k).map (·.q) = (ZC.abcMachine.toZP.conf k).map (·.q)
  rw [← ZC.conf_toZP]
  cases ZC.abcMachine.conf k <;> rfl

theorem opt_iff (x : Option ZP.Conf) (v : Nat) :
    (x.map (·.q) == some v) = true ↔ ∃ d, x = some d ∧ d.q = v := by
  cases x <;> simp

theorem pqh_iff (M : ZC.TM) (boop : Nat) : ZC.Pseudoquasihalts M boop ↔
    Recur (fun k => M.stateAt k == some boop) (fun k => M.stateAt k == some M.beep) := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, fun N => ?_⟩
    obtain ⟨i, j, a, b, c, d, e, f⟩ := hv N
    exact ⟨i, j, a, b, beq_iff_eq.2 c, beq_iff_eq.2 d,
      fun k h1 h2 => Bool.eq_false_iff.2 fun h => e k h1 h2 (beq_iff_eq.1 h), f⟩
  · rintro ⟨v, hv⟩
    refine ⟨v, fun N => ?_⟩
    obtain ⟨i, j, a, b, c, d, e, f⟩ := hv N
    exact ⟨i, j, a, b, beq_iff_eq.1 c, beq_iff_eq.1 d,
      fun k h1 h2 h => by have := e k h1 h2; simp [h] at this, f⟩

end ZP.AB

namespace ZC

open ZP ZP.AB in
theorem abcPseudoquasihalts_iff : Pseudoquasihalts abcMachine abcBoop ↔ ¬ ABC := by
  have hT : ∀ k, ∃ c, abcCert.L.conf k = some c := fun k => by
    obtain ⟨c, -, hc, -⟩ := lconf k; exact ⟨c, hc⟩
  have hTB : ∀ k, ∃ c, abcCertB.L.conf k = some c := fun k => by
    show ∃ c, abcLogicB.conf k = some c
    rw [confB]; exact hT k
  have hb : ∀ k, (abcMachine.stateAt k == some abcMachine.beep) = true ↔
      ∃ m, k = Cert.htime abcCert m ∧ evz cI m = true := fun k => by
    rw [st_eq, opt_iff]
    exact (Cert.event abcCert abcCert_ok hT k).trans
      (exists_congr fun m => and_congr_right fun _ => evL m)
  have ho : ∀ k, (abcMachine.stateAt k == some abcBoop) = true ↔
      ∃ m, k = Cert.htime abcCert m ∧ boz cI m = true := fun k => by
    rw [st_eq, opt_iff, show abcCert.T.conf k = abcCertB.T.conf k from tconf _ _ _ k]
    refine (Cert.event abcCertB abcCertB_ok hTB k).trans (exists_congr fun m => ?_)
    rw [htimeB]
    exact and_congr_right fun _ => boL m
  exact (pqh_iff _ _).trans ((recur_iff (Cert.htime abcCert) (Cert.htime_succ abcCert abcCert_ok hT)
    hb ho).trans logic.2)

end ZC
