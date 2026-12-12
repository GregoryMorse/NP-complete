module

public import ZP.Cryptid.Mersenne
public import ZP.Cryptid.Lychrel
public import ZP.Cryptid.Cuboid
public import ZP.Cryptid.ErdosMoser
public import ZP.Cryptid.ErdosStraus
public import ZP.Cryptid.Hadamard
public import ZP.Cryptid.Beal
public import ZP.Cryptid.Graceful
public import ZP.Cryptid.Gilbreath
public import ZP.Cryptid.Singmaster
public import ZP.Cryptid.ABC
public import ZP.Cryptid.BeepTr

public section

/-!
# Cryptids: proofs

Comparator (`comparator_cryptids.json`) checks that each declaration has exactly the statement in
`ChallengeCryptids.lean` and uses only the permitted axioms.
-/

theorem ZC.mersenne_quasihalts_iff : ZC.Quasihalts ZC.mersenneMachine ↔ ¬ ZC.MersennePrimes :=
  ZC.mersenneQuasihalts_iff

theorem ZC.lychrel_halts_iff : ZC.Halts ZC.lychrelMachine ↔ ¬ ZC.Lychrel196 :=
  ZC.lychrelHalts_iff

theorem ZC.cuboid_halts_iff : ZC.Halts ZC.cuboidMachine ↔ ¬ ZC.NoPerfectCuboid :=
  ZC.cuboidHalts_iff

theorem ZC.erdosMoser_halts_iff : ZC.Halts ZC.erdosMoserMachine ↔ ¬ ZC.ErdosMoser :=
  ZC.erdosMoserHalts_iff

theorem ZC.erdosStraus_halts_iff : ZC.Halts ZC.erdosStrausMachine ↔ ¬ ZC.ErdosStraus :=
  ZC.erdosStrausHalts_iff

theorem ZC.hadamard_halts_iff : ZC.Halts ZC.hadamardMachine ↔ ¬ ZC.Hadamard :=
  ZC.hadamardHalts_iff

theorem ZC.beal_halts_iff : ZC.Halts ZC.bealMachine ↔ ¬ ZC.Beal :=
  ZC.bealHalts_iff

theorem ZC.graceful_halts_iff : ZC.Halts ZC.gracefulMachine ↔ ¬ ZC.Graceful :=
  ZC.gracefulHalts_iff

theorem ZC.gilbreath_halts_iff : ZC.Halts ZC.gilbreathMachine ↔ ¬ ZC.Gilbreath :=
  ZC.gilbreathHalts_iff

theorem ZC.singmaster_quasihalts_iff : ZC.Quasihalts ZC.singmasterMachine ↔ ZC.Singmaster :=
  ZC.singmasterQuasihalts_iff

theorem ZC.abc_pseudoquasihalts_iff : ZC.Pseudoquasihalts ZC.abcMachine ZC.abcBoop ↔ ¬ ZC.ABC :=
  ZC.abcPseudoquasihalts_iff

theorem ZC.mersenne_tr_quasihalts_iff :
    ZC.QuasihaltsAt ZC.mersenneTrMachine 9 false ↔ ¬ ZC.MersennePrimes :=
  ZC.mersenneTr_quasihalts_iff

theorem ZC.twin_tr_quasihalts_iff :
    ZC.QuasihaltsAt ZC.twinTrMachine 4 false ↔ ¬ ZC.TwinPrimes :=
  ZC.twinTr_quasihalts_iff

theorem ZC.singmaster_tr_quasihalts_iff :
    ZC.QuasihaltsAt ZC.singmasterTrMachine 121 false ↔ ZC.Singmaster :=
  ZC.singmasterTr_quasihalts_iff

theorem ZC.abc_tr_pseudoquasihalts_iff :
    ZC.PseudoquasihaltsAt ZC.abcTrMachine (288, true) (286, false) ↔ ¬ ZC.ABC :=
  ZC.abcTr_pseudoquasihalts_iff

theorem ZC.collatz_quasihalts_iff : ZC.Quasihalts ZC.collatzMachine ↔ ¬ ZC.Collatz :=
  ZC.collatzQuasihalts_iff

theorem ZC.collatz_tr_quasihalts_iff :
    ZC.QuasihaltsAt ZC.collatzMachine 13 false ↔ ¬ ZC.Collatz :=
  ZC.collatzTr_quasihalts_iff
