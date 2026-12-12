module

public import ZP.BeepTr
public import ZP.MainTwin
public import ZP.Cryptid.Mersenne
public import ZP.Cryptid.Singmaster
public import ZP.Cryptid.ABC
public import ZP.Cryptid.Collatz

@[expose] public section

/-!
# Cryptids with beep transitions

Each beep-transition table (`machines/<name>_tr_native`, `cryptids/beeptr.py`) is its beep-state
table with the beep (and abc's boop) moved to the one instruction entering the beep (boop) state,
and states merged by a state map `f` (`ZP.Refines`). The beep-state table never halts, so the merged
table runs in lockstep with it (`ZP.quasihaltsAt_refine`), and the marked instruction runs one step
before each visit to the beep state (`ZP.quasihaltsAt_of_entry`).
-/

namespace ZP

/-- A run that is still going at unboundedly late times never halts. -/
theorem neverHalts_of_times {M : TM} (t : Nat → Nat) (ht : ∀ n, n ≤ t n)
    (h : ∀ n, ∃ c, M.conf (t n) = some c) : NeverHalts M := by
  intro k
  cases e : M.conf k with
  | some c => exact ⟨c, rfl⟩
  | none =>
    obtain ⟨c, hc⟩ := h k
    rw [TM.conf_none_le e (ht k)] at hc
    cases hc

/-- A compiled table whose logical machine never halts never halts. -/
theorem Cert.neverHalts (K : Cert) (hK : K.OK) (hT : ∀ k, ∃ c, K.L.conf k = some c) :
    NeverHalts K.T := by
  refine neverHalts_of_times (Cert.htime K) (fun n => ?_) (fun n => ?_)
  · induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => have := Cert.htime_succ K hK hT n; omega
  · obtain ⟨c, hc⟩ := hT n
    obtain ⟨d, hd, -⟩ := Cert.sim1 K hK n c hc
    exact ⟨d, hd⟩

/-- A table run through segments never halts. -/
theorem BR.neverHalts_of_segs {M : TM} (lay : Nat → BZ) (bad : Nat → Prop)
    (hstep : ∀ n, ∃ pl, 0 < pl ∧ TSeg M (lay n) pl (lay (n + 1)) (bad n))
    (h0 : ∃ k0, M.zconf k0 = some (lay 0)) : NeverHalts M := by
  refine neverHalts_of_times (BR.segTime lay bad hstep h0) (fun n => ?_) (fun n => ?_)
  · induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := (BR.segLen_spec lay bad hstep n).1
      show n + 1 ≤ BR.segTime lay bad hstep h0 n + BR.segLen lay bad hstep n
      omega
  · obtain ⟨c, hc, -⟩ := bzconf_rel M _ _ (BR.segTime_lay lay bad hstep h0 n)
    exact ⟨c, hc⟩

/-- Events of the marked instruction `(f qi, bi)` of the merged table are, one step later, the
visits of the original table to state `p`, entered only by `(qi, bi)`. -/
theorem ev_shift {M M' : TM} {f : Nat → Nat} (h : Refines M M' f) (hT : NeverHalts M) {p qi : Nat}
    {bi : Bool} (he : Entry M p qi bi) (hp : p ≠ 0)
    (hu : ∀ q, f q = f qi → q ≠ qi → M.act q bi = none) (k : Nat) :
    (∃ d, M.conf k = some d ∧ d.q = p) ↔ ∃ m, k = m + 1 ∧ M'.ExecAt (f qi) bi m := by
  cases k with
  | zero =>
    constructor
    · rintro ⟨d, hd, hq⟩
      cases hd
      exact absurd hq.symm hp
    · rintro ⟨m, hm, -⟩
      omega
  | succ m =>
    rw [entry_step he m, ← refine_exec h hT hu m]
    constructor
    · exact fun hx => ⟨m, rfl, hx⟩
    · rintro ⟨m', hm, hx⟩
      cases hm
      exact hx

end ZP

namespace ZC

theorem quasihaltsAt_iff (M : TM) (q : Nat) (b : Bool) :
    QuasihaltsAt M q b ↔ ZP.QuasihaltsAt M.toZP q b := by
  unfold QuasihaltsAt ZP.QuasihaltsAt
  refine exists_congr fun N => forall_congr' fun k => forall_congr' fun _ => ?_
  rw [← conf_toZP]
  cases M.conf k with
  | none => simp
  | some c =>
    constructor
    · intro h c' hc'
      cases hc'
      exact h c rfl
    · intro h c' hc'
      cases hc'
      exact h c.toZP rfl

theorem instrAt_iff (M : TM) (q : Nat) (b : Bool) (k : Nat) :
    (M.instrAt k == some (q, b)) = true ↔ M.toZP.ExecAt q b k := by
  unfold TM.instrAt ZP.TM.ExecAt
  rw [← conf_toZP]
  cases M.conf k with
  | none => simp
  | some c => simp [Conf.toZP]

theorem stateAt_iff (M : TM) (v k : Nat) :
    (M.stateAt k == some v) = true ↔ ∃ d, M.toZP.conf k = some d ∧ d.q = v := by
  unfold TM.stateAt
  rw [← conf_toZP]
  cases M.conf k with
  | none => simp
  | some c => simp [Conf.toZP]

theorem pqhAt_iff (M : TM) (beep boop : Nat × Bool) : PseudoquasihaltsAt M beep boop ↔
    ZP.Recur (fun k => M.instrAt k == some boop) (fun k => M.instrAt k == some beep) := by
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

/-- The state map of `mersenneTrMachine` (`machines/mersenne_tr_native_tr_native.json`). -/
def mersenneTrMap : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 8, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20]

/-- The state map of `twinTrMachine` (`machines/twinprime_tr_native_tr_native.json`). -/
def twinTrMap : List Nat :=
  [0, 1, 2, 3, 4, 3, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17]

/-- The state map of `singmasterTrMachine` (`machines/singmaster_tr_native_tr_native.json`). -/
def singmasterTrMap : List Nat :=
  [0, 1, 2, 3, 4, 5, 6, 38, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24,
   25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48,
   49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71, 72,
   73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95, 96,
   97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115, 116,
   117, 118, 119, 120, 121]

/-- The state map of `abcTrMachine` (`machines/abc_tr_native_tr_native.json`). -/
def abcTrMap : List Nat :=
  [0, 1, 156, 335, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23,
   24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47,
   48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63, 64, 65, 66, 67, 68, 69, 70, 71,
   72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 94, 95,
   96, 97, 98, 99, 100, 101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 111, 112, 113, 114, 115,
   116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126, 127, 128, 129, 130, 131, 132, 133, 134,
   135, 136, 137, 138, 139, 140, 141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152, 153,
   154, 155, 156, 157, 158, 159, 160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172,
   173, 174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191,
   192, 193, 194, 195, 196, 197, 198, 199, 200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210,
   211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229,
   230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247, 248,
   249, 250, 251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262, 263, 264, 265, 266, 267,
   268, 269, 270, 271, 272, 273, 274, 275, 276, 277, 278, 279, 280, 281, 282, 283, 284, 285, 286,
   287, 288, 289, 290, 291, 292, 293, 294, 295, 296, 297, 298, 299, 300, 301, 302, 303, 304, 305,
   306, 307, 308, 309, 310, 311, 312, 313, 314, 315, 316, 317, 318, 319, 320, 321, 322, 323, 324,
   325, 326, 327, 328, 329, 330, 331, 332, 333, 334, 335, 336]

theorem mersenne_neverHalts : ZP.NeverHalts mersenneMachine.toZP :=
  ZP.BR.neverHalts_of_segs ZP.Mers.lay ZP.Mers.bad ZP.Mers.mstep ZP.Mers.k0

theorem twin_neverHalts : ZP.NeverHalts ZP.twinMachine := by
  refine ZP.neverHalts_of_times ZP.twTime (fun n => ?_) (fun n => ?_)
  · induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
      have := (ZP.twLen_spec n).1
      show n + 1 ≤ ZP.twTime n + ZP.twLen n
      omega
  · obtain ⟨c, hc, -⟩ := ZP.bzconf_rel _ _ _ (ZP.twTime_lay n)
    exact ⟨c, hc⟩

theorem singmaster_neverHalts : ZP.NeverHalts singmasterMachine.toZP := by
  obtain ⟨S⟩ := ZP.SM.simB
  exact ZP.Cert.neverHalts ZP.singmasterCert ZP.singmasterCert_ok S.total

theorem abc_neverHalts : ZP.NeverHalts abcMachine.toZP := by
  refine ZP.Cert.neverHalts ZP.abcCert ZP.abcCert_ok fun k => ?_
  obtain ⟨c, -, hc, -⟩ := ZP.AB.lconf k
  exact ⟨c, hc⟩

theorem mersenneTr_quasihalts_iff : QuasihaltsAt mersenneTrMachine 9 false ↔ ¬ MersennePrimes := by
  rw [quasihaltsAt_iff, show (9 : Nat) = mersenneTrMap.getD 9 0 from rfl,
    ZP.quasihaltsAt_refine (f := fun q => mersenneTrMap.getD q 0) (M := mersenneMachine.toZP)
      (ZP.refinesB_spec (by decide +kernel)) mersenne_neverHalts
      (ZP.aloneB_spec (by decide +kernel)),
    ZP.quasihaltsAt_of_entry _ _ _ (ZP.entryB_spec (by decide +kernel)), ← quasihalts_iff]
  exact mersenneQuasihalts_iff

theorem twinTr_quasihalts_iff : QuasihaltsAt twinTrMachine 4 false ↔ ¬ TwinPrimes := by
  rw [quasihaltsAt_iff, show (4 : Nat) = twinTrMap.getD 4 0 from rfl,
    ZP.quasihaltsAt_refine (f := fun q => twinTrMap.getD q 0) (M := ZP.twinMachine)
      (ZP.refinesB_spec (by decide +kernel)) twin_neverHalts
      (ZP.aloneB_spec (by decide +kernel)),
    ZP.quasihaltsAt_of_entry _ _ _ (ZP.entryB_spec (by decide +kernel))]
  exact ZP.twinQuasihalts_iff

theorem singmasterTr_quasihalts_iff : QuasihaltsAt singmasterTrMachine 121 false ↔ Singmaster := by
  rw [quasihaltsAt_iff, show (121 : Nat) = singmasterTrMap.getD 122 0 from rfl,
    ZP.quasihaltsAt_refine (f := fun q => singmasterTrMap.getD q 0) (M := singmasterMachine.toZP)
      (ZP.refinesB_spec (by decide +kernel)) singmaster_neverHalts
      (ZP.aloneB_spec (by decide +kernel)),
    ZP.quasihaltsAt_of_entry _ _ _ (ZP.entryB_spec (by decide +kernel)), ← quasihalts_iff]
  exact singmasterQuasihalts_iff

theorem abcTr_pseudoquasihalts_iff :
    PseudoquasihaltsAt abcTrMachine (288, true) (286, false) ↔ ¬ ABC := by
  have hR : ZP.Refines abcMachine.toZP abcTrMachine.toZP fun q => abcTrMap.getD q 0 :=
    ZP.refinesB_spec (by decide +kernel)
  have hb : ∀ k, (abcMachine.stateAt k == some abcMachine.beep) = true ↔
      ∃ m, k = m + 1 ∧ (abcTrMachine.instrAt m == some (288, true)) = true := fun k => by
    rw [stateAt_iff]
    refine (ZP.ev_shift hR abc_neverHalts (qi := 290) (bi := true)
      (ZP.entryB_spec (by decide +kernel)) (by decide) (ZP.aloneB_spec (by decide +kernel)) k).trans
      (exists_congr fun m => and_congr_right fun _ => (instrAt_iff _ _ _ m).symm)
  have ho : ∀ k, (abcMachine.stateAt k == some abcBoop) = true ↔
      ∃ m, k = m + 1 ∧ (abcTrMachine.instrAt m == some (286, false)) = true := fun k => by
    rw [stateAt_iff]
    refine (ZP.ev_shift hR abc_neverHalts (qi := 288) (bi := false)
      (ZP.entryB_spec (by decide +kernel)) (by decide) (ZP.aloneB_spec (by decide +kernel)) k).trans
      (exists_congr fun m => and_congr_right fun _ => (instrAt_iff _ _ _ m).symm)
  rw [pqhAt_iff, ← (ZP.recur_iff (· + 1) (fun n => Nat.lt_succ_self _) hb ho),
    ← ZP.AB.pqh_iff]
  exact abcPseudoquasihalts_iff

/-- Collatz: the beep state O is entered only by N reading 0, so the table itself, with that
instruction marked, is the beep-transition machine. -/
theorem collatzTr_quasihalts_iff : QuasihaltsAt collatzMachine 13 false ↔ ¬ Collatz := by
  rw [quasihaltsAt_iff, ZP.quasihaltsAt_of_entry _ _ _ (ZP.entryB_spec (by decide +kernel)),
    ← quasihalts_iff]
  exact collatzQuasihalts_iff

end ZC
