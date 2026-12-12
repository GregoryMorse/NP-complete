import CompactWitnesses
import MatchingTransfers
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace MatchingChoices
open NPFormal NPFormal.ExactOneMatching
open NPFormal.MatchingPorts (Axis Perfect)
open NPFormal.PermutationMatrix (ExactlyOne)
open NPFormal.MatchingOccurrenceCycle (next previous)

open NPFormal.MatchingPorts (perfectProblem)
open NPFormal.TripleBridge (sourceProblem Kind)
variable (kind : Kind) (exact : kind.exact=true) (free : kind.normalized=false)
include exact free

def decision : DecisionReduction (sourceProblem kind) perfectProblem where
  map p := target p.val .decision
  correct p := by
    constructor
    · rintro ⟨w,ok⟩
      have sat := (source_semantics p.val w kind exact free).mpr ok
      exact ⟨⟨pack p.val .decision w false,(forward _ _ _ _ sat).1⟩⟩
    · rintro ⟨w,ok⟩
      have sat := (reverse p.val .decision w ok).1
      exact ⟨⟨decode p.val .decision w,(source_semantics _ _ kind exact free).mp sat⟩⟩

def parsimonious : ParsimoniousReduction (sourceProblem kind) perfectProblem where
  map p := target p.val .exact
  witnesses p := {
    encode w := ⟨pack p.val .exact w.val false,
      (forward _ _ _ _ ((source_semantics _ _ kind exact free).mpr w.property)).1⟩
    decode w := ⟨decode p.val .exact w.val,
      (source_semantics _ _ kind exact free).mp (reverse _ _ _ w.property).1⟩
    decode_encode w := Subtype.ext ((forward p.val .exact w.val false
      ((source_semantics _ _ kind exact free).mpr w.property)).2.1 (by decide))
    encode_decode w := Subtype.ext (reverse p.val .exact w.val w.property).2
  }

def divided : UniformReduction (sourceProblem kind) perfectProblem where
  map p := target p.val .strict
  factor _ := 2
  positive _ := by decide
  witnesses p := {
    encode w :=
      (⟨decode p.val .strict w.val,
        (source_semantics _ _ kind exact free).mp (reverse _ _ _ w.property).1⟩,
       WitnessEquiv.boolFin.encode (digit p.val .strict w.val))
    decode v := ⟨pack p.val .strict v.1.val (WitnessEquiv.boolFin.decode v.2),
      (forward _ _ _ _ ((source_semantics _ _ kind exact free).mpr v.1.property)).1⟩
    decode_encode w := Subtype.ext (by
      change pack p.val .strict (decode _ .strict w.val)
        (WitnessEquiv.boolFin.decode (WitnessEquiv.boolFin.encode (digit p.val .strict w.val))) = _
      rw [WitnessEquiv.boolFin.decode_encode]
      exact (reverse p.val .strict w.val w.property).2)
    encode_decode v := by
      have ok := forward p.val .strict v.1.val (WitnessEquiv.boolFin.decode v.2)
        ((source_semantics _ _ kind exact free).mpr v.1.property)
      exact Prod.ext (Subtype.ext (ok.2.1 (by decide)))
        ((congrArg WitnessEquiv.boolFin.encode (ok.2.2 rfl)).trans (WitnessEquiv.boolFin.encode_decode _))
  }

/- Both ends may change by any bijection. This includes all the checked
exact-one prefixes and the fixed threshold, packing and X3C adapters. -/
variable {S T : Problem}
variable (before : ParsimoniousReduction S (sourceProblem kind))
variable (after : ParsimoniousReduction perfectProblem T)
include before after

def route := (before.trans (parsimonious kind exact free)).trans after

def taggedRoute := (before.toUniform.trans (divided kind exact free)).trans after.toUniform

def decisionRoute : DecisionReduction S T where
  map s := after.map ((decision kind exact free).map (before.map s))
  correct s := (before.preserves_decision s).trans
    (((decision kind exact free).correct _).trans (after.preserves_decision _))

variable (s : S.Instance)
  [BEq (Solutions S s)] [LawfulBEq (Solutions S s)] (src : Enumeration (Solutions S s))

theorem exact_count (dst : Enumeration (Solutions T ((route kind exact free before after).map s))) :
    dst.values.length = src.values.length :=
  witness_count_eq ((route kind exact free before after).witnesses s).symm dst src

theorem divided_count (dst : Enumeration (Solutions T ((taggedRoute kind exact free before after).map s))) :
    dst.values.length = src.values.length*2 ∧ dst.values.length/2 = src.values.length :=
  let e := (taggedRoute kind exact free before after).witnesses s
  ⟨uniform_count_eq e src dst,uniform_count_recover e
    ((taggedRoute kind exact free before after).positive s) src dst⟩

end MatchingChoices
