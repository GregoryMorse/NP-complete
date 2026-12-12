import CountRecoverySearch
import RankedILPActive
import ILPFreePrefix
import RankedProductCNF
import NPFormal.ILPCountBounds

/- Ordinary rank words for a packed binary ILP with an optional free prefix. -/

namespace NPFormal.RankedILPInterval

open LaminarRadix BinaryILP CountRecoverySearch

def positiveLayout (free odd : Nat) : Instance :=
  ILPFreePrefix.prepend free (RankedILPActive.emit odd)

def positiveCode (free odd : Nat) (positive : 0 < odd) :
    WitnessEquiv (Fin (2^free * odd)) (Solutions problem (positiveLayout free odd)) :=
  (RankedProductCNF.splitRank (2^free) odd (Nat.two_pow_pos _)).trans
    (((packedFreeCode free).symm.product (RankedILPActive.code odd positive)).trans
      (ILPFreePrefix.code free (RankedILPActive.emit odd)))

def emit (count : Nat) : Instance :=
  if 0 < count then positiveLayout (splitTwos count).1 (splitTwos count).2 else falseInstance

private def emptyCode : WitnessEquiv (Fin 0) (Solutions problem falseInstance) where
  encode r := r.elim0
  decode w := (false_empty w).elim
  decode_encode r := r.elim0
  encode_decode w := (false_empty w).elim

def code (count : Nat) : WitnessEquiv (Fin count) (Solutions problem (emit count)) := by
  by_cases positive : 0 < count
  · rw [emit, ite_eq_left positive]
    have spec := splitTwos_spec count positive
    have oddPositive : 0 < (splitTwos count).2 := by have odd := spec.2; omega
    exact (WitnessEquiv.finCast spec.1).trans (positiveCode _ _ oddPositive)
  · have zero : count = 0 := by omega
    subst count
    exact emptyCode

theorem emitted_count (count : Nat) : ILPCountBounds.models (emit count) = count := by
  let entries := ILPCountBounds.modelEnumeration (emit count)
  calc
    _ = entries.values.length := (ILPCountBounds.modelEnumeration_length _).symm
    _ = (finEnumeration count).values.length := witness_count_eq (code count).symm entries (finEnumeration count)
    _ = count := by simp [finEnumeration]

def taggedCode (count factor : Nat) (positive : 0 < factor) :
    WitnessEquiv (Fin count × Fin factor) (Solutions problem (emit (count*factor))) :=
  (WitnessEquiv.finProduct count factor positive).trans (code (count*factor))

theorem recover_count (count factor : Nat) (positive : 0 < factor) :
    ILPCountBounds.models (emit (count*factor)) / factor = count := by
  rw [emitted_count, Nat.mul_div_cancel _ positive]

theorem width_pow_mul (free odd : Nat) (positive : 0 < odd) :
    OrdinalBits.width (2^free * odd) = free + OrdinalBits.width odd := by
  induction free with
  | zero => simp
  | succ a ih =>
    have step := RankedCNF.two_tag_variables (count := 2^a * odd)
      (Nat.mul_pos (Nat.two_pow_pos _) positive)
    change OrdinalBits.width ((2^a * odd)*2) = OrdinalBits.width (2^a*odd) + 1 at step
    have product : 2^(a+1)*odd = (2^a*odd)*2 := by
      rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm 2 odd, ← Nat.mul_assoc]
    rw [product, step, ih]
    omega

theorem vars (count : Nat) : (emit count).n = OrdinalBits.width count := by
  by_cases positive : 0 < count
  · rw [emit, ite_eq_left positive]
    have spec := splitTwos_spec count positive
    have oddPositive : 0 < (splitTwos count).2 := by have odd := spec.2; omega
    change (splitTwos count).1 + OrdinalBits.width (splitTwos count).2 = OrdinalBits.width count
    exact (width_pow_mul _ _ oddPositive).symm.trans (congrArg OrdinalBits.width spec.1.symm)
  · have zero : count = 0 := by omega
    subst count
    rfl

theorem variable_minimum (count : Nat) (other : Instance) (same : ILPCountBounds.models other = count) :
    (emit count).n ≤ other.n := by
  have capacity := CountCubes.count_le (ILPCountBounds.truth other)
  change ILPCountBounds.models other ≤ 2^other.n at capacity
  rw [same] at capacity
  rw [vars]
  exact (OrdinalBits.width_le_iff count other.n).mpr capacity

theorem strict_variable_minimum (count factor : Nat) (positive : 0 < count) (strict : 1 < factor)
    (other : Instance) (same : ILPCountBounds.models other = count*factor) :
    (emit count).n + 1 ≤ other.n := by
  have capacity := CountCubes.count_le (ILPCountBounds.truth other)
  change ILPCountBounds.models other ≤ 2^other.n at capacity
  rw [same, Nat.mul_comm count factor] at capacity
  rw [vars]
  exact OrdinalBits.strict_width positive strict capacity

end NPFormal.RankedILPInterval
