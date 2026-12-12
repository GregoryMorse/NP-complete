import LaminarSparseRank
import RankedCNF

/- Compose ordinary sparse Exact Cover witnesses with the single-interval SAT compiler. -/

namespace NPFormal.LaminarCNFRoute

open LaminarSupports LaminarAnalyze LaminarRank LaminarSparseRank RankedCNF

abbrev count (p : SparseCover.Instance) (blocks : List (Support p.rows.length)) : Nat :=
  sourceCount (indexedColumns (SparseCover.indexed p)) blocks

def exactRanked (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) :
    WitnessEquiv (Solutions SparseCover.problem p) (Solutions satProblem (emit (count p blocks))) :=
  (sparseRank p blocks ranked).trans (exactCode (count p blocks))

def exactInfeasible (p : SparseCover.Instance) (rejected : analyzeSparse p = .infeasible) :
    WitnessEquiv (Solutions SparseCover.problem p) (Solutions satProblem (emit 0)) where
  encode w := (infeasible_has_no_witness p rejected w).elim
  decode w := ((exactCode 0).decode w).elim0
  decode_encode w := (infeasible_has_no_witness p rejected w).elim
  encode_decode w := ((exactCode 0).decode w).elim0

def compile (p : SparseCover.Instance) :
    Option (Σ target : CNF, WitnessEquiv (Solutions SparseCover.problem p) (Solutions satProblem target)) :=
  match h : analyzeSparse p with
  | .infeasible => some ⟨emit 0, exactInfeasible p h⟩
  | .crossing => none
  | .ranked blocks => some ⟨emit (count p blocks), exactRanked p blocks h⟩

def taggedRanked (p : SparseCover.Instance) (blocks : List (Support p.rows.length))
    (ranked : analyzeSparse p = .ranked blocks) (factor : Nat) (positive : 0 < factor) :
    WitnessEquiv (Solutions SparseCover.problem p × Fin factor)
      (Solutions satProblem (emit (count p blocks * factor))) :=
  ((sparseRank p blocks ranked).product (WitnessEquiv.refl (Fin factor))).trans
    (taggedCode (count p blocks) factor positive)

def decision (p : SparseCover.Instance) : Option CNF :=
  match analyzeSparse p with
  | .infeasible => some (emit 0)
  | .crossing => none
  | .ranked _ => some (emit 1)

theorem decision_correct (p : SparseCover.Instance) (target : CNF) (selected : decision p = some target) :
    Nonempty (Solutions SparseCover.problem p) ↔ Nonempty (Solutions satProblem target) := by
  cases status : analyzeSparse p with
  | infeasible =>
    simp only [decision, status, Option.some.injEq] at selected
    subst target
    exact ⟨fun ⟨w⟩ => (infeasible_has_no_witness p status w).elim,
      fun ⟨w⟩ => ((exactCode 0).decode w).elim0⟩
  | crossing => simp [decision, status] at selected
  | ranked blocks =>
    simp only [decision, status, Option.some.injEq] at selected
    subst target
    exact ⟨fun _ => ⟨(exactCode 1).encode ⟨0, by decide⟩⟩,
      fun _ => ranked_has_witness p blocks status⟩

end NPFormal.LaminarCNFRoute
