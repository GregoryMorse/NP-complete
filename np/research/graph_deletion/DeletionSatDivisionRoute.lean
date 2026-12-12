import DeletionSatDivision
import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSatDivisionRoute
open DeletionSatSource (portProblem)
open ReductionRoute

def route : Route satProblem portProblem :=
  .cons TypedCNF.exactPrefix.toUniform
    (.cons DeletionSatDivision.reduction (.identity _))

theorem output_eq (p : CNF) :
    evaluate route p = DeletionSatDecision.output (TypedCNF.exactPrefix.map p).val := rfl

theorem factor_eq (p : CNF) :
    (factorTrace route p).prod = DeletionSatDivision.factor (TypedCNF.exactPrefix.map p).val := by
  change 1 * (DeletionSatDivision.factor (TypedCNF.exactPrefix.map p).val * 1) = _
  simp

def witnesses (p : CNF) :
    WitnessEquiv (Solutions portProblem (evaluate route p))
      (Solutions satProblem p × Fin (DeletionSatDivision.factor (TypedCNF.exactPrefix.map p).val)) := by
  rw [← factor_eq p]
  exact witnessed route p

theorem count_law (p : CNF) [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (Solutions portProblem (evaluate route p))) :
    target.values.length = source.values.length * DeletionSatDivision.factor (TypedCNF.exactPrefix.map p).val :=
  uniform_count_eq (witnesses p) source target

theorem recover_count (p : CNF) [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (Solutions portProblem (evaluate route p))) :
    target.values.length / DeletionSatDivision.factor (TypedCNF.exactPrefix.map p).val = source.values.length :=
  uniform_count_recover (witnesses p) (DeletionSatDivision.factor_positive _) source target

end NPFormal.DeletionSatDivisionRoute
