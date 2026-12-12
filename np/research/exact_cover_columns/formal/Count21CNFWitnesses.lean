import Count21CNFFrontier
import NPFormal.FiniteCNF

namespace NPFormal.Count21CNFWitnesses

open GadgetSubstitution CountCubes Count21CNFFrontier

/-- Rank the ordinary SAT witnesses using the canonical Boolean enumeration. -/
def targetRank {n m : Nat} (rows : Formula (Fin n)) (models : count (evaluate .cnf rows) = m) :
    WitnessEquiv (Fin m) (Solutions satProblem (FiniteCNF.formula n rows)) := by
  let valid := {a : Fin n → Bool // evaluate .cnf rows a = true}
  let decideWord := CanonicalColumns.columnDecidableEq n
  let equal (a b : valid) : Bool := @decide (a.val = b.val) (decideWord a.val b.val)
  letI : BEq valid := ⟨equal⟩
  letI : LawfulBEq valid :=
    { eq_of_beq := by
        intro a b h
        change equal a b = true at h
        exact Subtype.ext (@of_decide_eq_true _ (decideWord a.val b.val) h)
      rfl := by
        intro a
        change equal a a = true
        exact @decide_eq_true _ (decideWord a.val a.val) rfl }
  let entries := FiniteModels.filterEnumeration (CanonicalColumns.columns n) (evaluate .cnf rows)
  have size : entries.values.length = m := (FiniteModels.filterEnumeration_length _ _).trans models
  exact (WitnessEquiv.finCast size.symm).trans
    (entries.index.symm.trans (FiniteCNF.formulaWitnesses n rows))

def compactCodec : WitnessEquiv (Fin 21) (Solutions satProblem (FiniteCNF.formula 5 compact)) :=
  targetRank compact compact_models

def binaryCodec : WitnessEquiv (Fin 21) (Solutions satProblem (FiniteCNF.formula 6 binary)) :=
  targetRank binary binary_models

def divisionCodec :
    WitnessEquiv (Fin 21 × Fin 3) (Solutions satProblem (FiniteCNF.formula 6 division)) :=
  (WitnessEquiv.finProduct 21 3 (by decide)).trans (targetRank division division_models)

end NPFormal.Count21CNFWitnesses
