import PartitionBinaryMinima
import NPFormal.Numeric.PartitionPayloadAttainment
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionFourPayload
open CliquePartitionWords (Instance problem)
open PartitionBinaryCNF (cap twoCodec)
open PartitionCore (truth raw)
open PartitionPayload (payload rawExact normalizedStrict decisionTrue)

def sourceBits {p : Instance} (four : p.graph.n=4) (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) :
    WitnessEquiv (Solutions problem p) (Fin 3 → Bool) := by
  have size : p.graph.n-1=3 := by omega
  exact size ▸ twoCodec p sign two complete

variable {p : Instance} (four : p.graph.n=4) (sign : 0≤p.bound)
  (two : cap p=2) (complete : PartitionBinaryPlan.nonedges p.graph=[])

def normalizedExactWitnesses :
    WitnessEquiv (Solutions problem p) (Solutions PartitionSum.problem FreeThreePartition.output) :=
  (sourceBits four sign two complete).trans FreeThreePartition.freeWitnesses

def rawExactWitnesses :
    WitnessEquiv (Solutions problem p) (Solutions PartitionOrientation.problem rawExact) :=
  (sourceBits four sign two complete).trans PartitionPayload.rawExactWitnesses

def rawStrictWitnesses :
    WitnessEquiv (Solutions problem p × Fin 2)
      (Solutions PartitionOrientation.problem FreeThreePartition.output) :=
  ((sourceBits four sign two complete).product WitnessEquiv.boolFin.symm).trans
    PartitionPayload.rawStrictWitnesses

def normalizedStrictWitnesses :
    WitnessEquiv (Solutions problem p × Fin 2) (Solutions PartitionSum.problem normalizedStrict) :=
  let e := sourceBits four sign two complete
  { encode s := PartitionPayload.normalizedStrictWitnesses.encode (WitnessEquiv.boolFin.decode s.2,e.encode s.1)
    decode t :=
      let a := PartitionPayload.normalizedStrictWitnesses.decode t
      (e.decode a.2,WitnessEquiv.boolFin.encode a.1)
    decode_encode s := by
      simp only [PartitionPayload.normalizedStrictWitnesses.decode_encode,e.decode_encode,WitnessEquiv.boolFin.encode_decode]
    encode_decode t := by
      simp only [e.encode_decode,WitnessEquiv.boolFin.decode_encode]
      exact PartitionPayload.normalizedStrictWitnesses.encode_decode t }

include four sign two complete

theorem normalized_exact_minimum (target : PartitionSum.Instance)
    (codec : WitnessEquiv (Solutions problem p) (Solutions PartitionSum.problem target)) :
    payload FreeThreePartition.output≤payload target := by
  change 14≤payload target
  apply PartitionPayload.normalized_uniform_minimum target 1 (by decide)
  exact FreeThreePartition.count_free (truth target.items)
    ((sourceBits four sign two complete).symm.trans codec)

theorem raw_exact_minimum (target : PartitionSum.Instance)
    (codec : WitnessEquiv (Solutions problem p) (Solutions PartitionOrientation.problem target)) :
    payload rawExact≤payload target := by
  change 10≤payload target
  exact PartitionPayload.raw_exact_minimum target (FreeThreePartition.count_free (raw target.items)
    ((sourceBits four sign two complete).symm.trans codec))

theorem normalized_strict_minimum (target : PartitionSum.Instance) (d : Nat) (strict : 2≤d)
    (codec : WitnessEquiv (Solutions problem p × Fin d) (Solutions PartitionSum.problem target)) :
    payload normalizedStrict≤payload target := by
  change 16≤payload target
  exact PartitionPayload.normalized_strict_minimum target d strict (PartitionPayload.counted_free (truth target.items) d
    (((sourceBits four sign two complete).symm.product (WitnessEquiv.refl _)).trans codec))

theorem raw_strict_minimum (target : PartitionSum.Instance) (d : Nat) (strict : 2≤d)
    (codec : WitnessEquiv (Solutions problem p × Fin d) (Solutions PartitionOrientation.problem target)) :
    payload FreeThreePartition.output≤payload target := by
  change 14≤payload target
  exact PartitionPayload.raw_strict_minimum target d strict (PartitionPayload.counted_free (raw target.items) d
    (((sourceBits four sign two complete).symm.product (WitnessEquiv.refl _)).trans codec))

theorem decision_optima (target : PartitionSum.Instance) :
    Nonempty (Solutions problem p) ∧ Nonempty (Solutions PartitionSum.problem decisionTrue) ∧
    Nonempty (Solutions PartitionOrientation.problem decisionTrue) ∧ payload decisionTrue≤payload target :=
  ⟨⟨(sourceBits four sign two complete).decode (fun _ => false)⟩,
   ⟨⟨Fin.elim0,PartitionPayload.decisionTrue_attains.1⟩⟩,
   ⟨⟨Fin.elim0,PartitionPayload.decisionTrue_attains.2.1⟩⟩,Nat.zero_le _⟩

end NPFormal.PartitionFourPayload
