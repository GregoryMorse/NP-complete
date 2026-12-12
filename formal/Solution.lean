module

public import ZP

public section

/-!
# Proof

Comparator checks that this declaration has exactly the statement in
`Challenge.lean` and uses only the permitted axioms.
-/

theorem ZP.zp_quasihalts_iff_sentence : ZP.Quasihalts ZP.zpMachine ↔ ZP.Sentence :=
  ZP.zp_quasihalts_iff_abstract.trans ZP.abstractQuasihalts_iff_sentence

theorem ZP.zpp_quasihalts_iff_sentence : ZP.Quasihalts ZP.zppMachine ↔ ZP.SentencePP :=
  ZP.zppQuasihalts_iff_sentence

theorem ZP.zps_quasihalts_iff_sentence : ZP.Quasihalts ZP.zpsMachine ↔ ZP.SentencePS :=
  ZP.zpsQuasihalts_iff_sentence

theorem ZP.zfac_quasihalts_iff_sentence : ZP.Quasihalts ZP.zfacMachine ↔ ZP.SentenceF :=
  ZP.zfacQuasihalts_iff_sentence

theorem ZP.zdl_quasihalts_iff_sentence : ZP.Quasihalts ZP.zdlMachine ↔ ZP.SentenceD :=
  ZP.zdlQuasihalts_iff_sentence

theorem ZP.zgi_quasihalts_iff_sentence : ZP.Quasihalts ZP.zgiMachine ↔ ZP.SentenceG :=
  ZP.zgiQuasihalts_iff_sentence

theorem ZP.zntt_quasihalts_iff_sentence :
    ZP.Quasihalts ZP.znttMachine ↔ ZP.SentenceN ZP.primeN :=
  ZP.NTT.znttQuasihalts_iff_sentence

theorem ZP.zmul_quasihalts_iff_sentence : ZP.Quasihalts ZP.zmulMachine ↔ ZP.SentenceMul :=
  ZP.zmulQuasihalts_iff_sentence

theorem ZP.zconp_quasihalts_iff_sentence : ZP.Quasihalts ZP.zconpMachine ↔ ZP.SentenceConp :=
  ZP.zconpQuasihalts_iff_sentence

theorem ZP.twin_quasihalts_iff : ZP.Quasihalts ZP.twinMachine ↔ ¬ ZP.TwinPrimes :=
  ZP.twinQuasihalts_iff

theorem ZP.zbpp_quasihalts_iff_sentence : ZP.Quasihalts ZP.zbppMachine ↔ ZP.SentenceBPP :=
  ZP.zbppQuasihalts_iff_sentence

theorem ZP.zppoly_quasihalts_iff_sentence : ZP.Quasihalts ZP.zppolyMachine ↔ ZP.SentencePoly :=
  ZP.zppolyQuasihalts_iff_sentence

theorem ZP.zmm_quasihalts_iff_sentence : ZP.Quasihalts ZP.zmmMachine ↔ ZP.SentenceMM :=
  ZP.zmmQuasihalts_iff_sentence

theorem ZP.zlp_quasihalts_iff_sentence : ZP.Quasihalts ZP.zlpMachine ↔ ZP.SentenceLP :=
  ZP.zlpQuasihalts_iff_sentence

theorem ZP.zlnl_quasihalts_iff_sentence : ZP.Quasihalts ZP.zlnlMachine ↔ ZP.SentenceLNL :=
  ZP.zlnlQuasihalts_iff_sentence

theorem ZP.beep_transitions : ∀ x ∈ [(ZP.zpMachine, 10, true), (ZP.zppMachine, 15, true), (ZP.zpsMachine, 10, true), (ZP.zfacMachine, 5, true), (ZP.zdlMachine, 4, true), (ZP.zgiMachine, 4, true), (ZP.znttMachine, 441, false), (ZP.zmulMachine, 30, false), (ZP.zconpMachine, 7, false), (ZP.twinMachine, 5, false), (ZP.zbppMachine, 15, true), (ZP.zppolyMachine, 308, false), (ZP.zmmMachine, 30, false), (ZP.zlpMachine, 6, true), (ZP.zlnlMachine, 6, true)],
    (ZP.QuasihaltsAt x.1 x.2.1 x.2.2 ↔ ZP.Quasihalts x.1) := by
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
  first
  | exact ZP.quasihaltsAt_of_halt _ _ (by decide +kernel)
  | exact ZP.quasihaltsAt_of_entry _ _ _ (ZP.entryB_spec (by decide +kernel))
