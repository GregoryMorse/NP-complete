module

public import ZP.Cryptid.Mersenne

public section

/-!
# Cryptids: proofs

Comparator (`comparator_cryptids.json`) checks that each declaration has exactly the statement in
`ChallengeCryptids.lean` and uses only the permitted axioms.
-/

theorem ZC.mersenne_quasihalts_iff : ZC.Quasihalts ZC.mersenneMachine ↔ ¬ ZC.MersennePrimes :=
  ZC.mersenneQuasihalts_iff
