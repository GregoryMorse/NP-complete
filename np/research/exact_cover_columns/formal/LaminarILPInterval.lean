import LaminarCNFRoute
import RankedILPInterval

/- Ordinary sparse Exact Cover witnesses in the signed single-radix encoding. -/

namespace NPFormal.LaminarILPInterval

open LaminarSupports LaminarAnalyze LaminarSparseRank

def exactRanked (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) :
    WitnessEquiv (Solutions SparseCover.problem p)
      (Solutions BinaryILP.problem (RankedILPInterval.emit (LaminarCNFRoute.count p blocks))) :=
  (sparseRank p blocks ranked).trans (RankedILPInterval.code _)

def compile (p : SparseCover.Instance) :
    Option (Σ target : BinaryILP.Instance,
      WitnessEquiv (Solutions SparseCover.problem p) (Solutions BinaryILP.problem target)) :=
  match h : analyzeSparse p with
  | .infeasible =>
    some ⟨RankedILPInterval.emit 0,
      ((LaminarCNFRoute.exactInfeasible p h).trans (RankedCNF.exactCode 0).symm).trans
        (RankedILPInterval.code 0)⟩
  | .crossing => none
  | .ranked blocks =>
    some ⟨RankedILPInterval.emit (LaminarCNFRoute.count p blocks), exactRanked p blocks h⟩

def taggedRanked (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) (factor : Nat) (positive : 0 < factor) :
    WitnessEquiv (Solutions SparseCover.problem p × Fin factor)
      (Solutions BinaryILP.problem (RankedILPInterval.emit (LaminarCNFRoute.count p blocks * factor))) :=
  ((sparseRank p blocks ranked).product (WitnessEquiv.refl (Fin factor))).trans
    (RankedILPInterval.taggedCode _ factor positive)

def decision (p : SparseCover.Instance) : Option BinaryILP.Instance :=
  match analyzeSparse p with
  | .infeasible => some BinaryILP.falseInstance
  | .crossing => none
  | .ranked _ => some BinaryILP.trueInstance

theorem decision_correct (p : SparseCover.Instance) (target : BinaryILP.Instance)
    (selected : decision p = some target) :
    Nonempty (Solutions SparseCover.problem p) ↔ Nonempty (Solutions BinaryILP.problem target) := by
  cases status : analyzeSparse p with
  | infeasible =>
    simp only [decision, status, Option.some.injEq] at selected
    subst target
    exact ⟨fun ⟨w⟩ => (infeasible_has_no_witness p status w).elim,
      fun ⟨w⟩ => (BinaryILP.false_empty w).elim⟩
  | crossing => simp [decision, status] at selected
  | ranked blocks =>
    simp only [decision, status, Option.some.injEq] at selected
    subst target
    exact ⟨fun _ => ⟨⟨BinaryILP.emptyWord, BinaryILP.true_accepts _⟩⟩,
      fun _ => ranked_has_witness p blocks status⟩

end NPFormal.LaminarILPInterval
