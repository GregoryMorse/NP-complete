import SquarePlan
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SquareCut
open SatCutCompiler (signed signed_nonempty signed_saturates impossible
  empty_has_no_witness impossible_has_no_witness)

def general (p : CNF) : CutBridge.Instance := SquarePlan.output (signed p)

def generalWitnesses (p : CNF) :
    WitnessEquiv (Solutions satProblem p) (Solutions CutBridge.problem (general p)) :=
  ((SatCutTape.witnesses p).trans (QuboSignedCut.witnesses (SatCutTape.instanceOf p))).trans
    (SquarePlan.witnesses (signed p) (signed_nonempty p)
      (signed_saturates p))

def output (p : CNF) : CutBridge.Instance :=
  if []∈p.clauses then impossible
  else if SatCutUnits.allUnits p then
    if SatCutUnits.conflict p then impossible else SatCutUnits.output p
  else general p

def witnesses (p : CNF) :
    WitnessEquiv (Solutions satProblem p) (Solutions CutBridge.problem (output p)) := by
  unfold output
  split
  · exact FiniteResolution.empty (empty_has_no_witness p ‹[]∈p.clauses›) impossible_has_no_witness
  · split
    · rename_i units
      split
      · exact FiniteResolution.empty
          (SatCutUnits.conflict_no_witness p units ‹SatCutUnits.conflict p=true›) impossible_has_no_witness
      · exact SatCutUnits.witnesses p units
    · exact generalWitnesses p

def sat : ParsimoniousReduction satProblem CutBridge.problem :=
  ⟨output,witnesses⟩

def three : ParsimoniousReduction NumericRoutes.threeSatProblem CutBridge.problem :=
  TypedCNF.inclusion.trans sat

theorem simple (p : CNF) : (SatCutSimple.keys (output p).edges).Nodup := by
  by_cases empty : []∈p.clauses
  · rw [output,ite_eq_left empty]
    exact List.nodup_nil
  · by_cases units : SatCutUnits.allUnits p=true
    · by_cases bad : SatCutUnits.conflict p=true
      · rw [output,ite_eq_right empty,ite_eq_left units,ite_eq_left bad]
        exact List.nodup_nil
      · rw [output,ite_eq_right empty,ite_eq_left units,ite_eq_right bad]
        exact SatCutSimple.unit_keys p
    · rw [output,ite_eq_right empty,ite_eq_right units]
      exact SquarePlan.simple _ (SatCutSimple.signed_keys p)

theorem counts (p : CNF) [BEq (Solutions CutBridge.problem (output p))]
    [LawfulBEq (Solutions CutBridge.problem (output p))]
    (a : Enumeration (Solutions satProblem p)) (b : Enumeration (Solutions CutBridge.problem (output p))) :
    a.values.length = b.values.length :=
  witness_count_eq (B := Solutions CutBridge.problem (output p)) (witnesses p) a b

end NPFormal.SquareCut
