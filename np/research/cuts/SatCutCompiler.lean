import SatCutTape
import SatCutUnits
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatCutCompiler

def impossible : CutBridge.Instance := ⟨0,[],1⟩

theorem impossible_has_no_witness (w : Solutions CutBridge.problem impossible) : False := by
  have hit := w.property.2
  change (1 : Int)≤0 at hit
  omega

theorem empty_has_no_witness (p : CNF) (empty : []∈p.clauses) (w : Solutions satProblem p) : False := by
  have all := (PalomarBridge.satisfied_iff_all p w.val).mp w.property
  have hit := List.all_eq_true.mp all [] empty
  contradiction

def signed (p : CNF) : SignedCut.Instance := QuboSignedCut.output (SatCutTape.instanceOf p)

def pathCount (compact : Bool) (p : CNF) : Nat :=
  if compact then 2 else WeightedCutExpansion.registeredPaths (signed p)

theorem enough (compact : Bool) (p : CNF) : 2≤pathCount compact p := by
  cases compact
  · exact WeightedCutExpansion.registered_positive (signed p)
  · exact Nat.le_refl _

def general (compact : Bool) (p : CNF) : CutBridge.Instance :=
  WeightedCutExpansion.output (signed p) (pathCount compact p) (enough compact p)

theorem signed_nonempty (p : CNF) : 0<(signed p).n := by
  change 0<(SatCutTape.instanceOf p).n+1
  omega

theorem signed_saturates (p : CNF) (w : Fin (signed p).n → Bool) (anchor : CutBridge.firstFalse (signed p).n w) :
    SignedCut.score (signed p) w≤(signed p).threshold := by
  apply QuboSignedCut.saturates
  · exact fun a => (SatCutTape.energy p a).1
  · exact anchor

def generalWitnesses (compact : Bool) (p : CNF) :
    WitnessEquiv (Solutions satProblem p) (Solutions CutBridge.problem (general compact p)) :=
  ((SatCutTape.witnesses p).trans (QuboSignedCut.witnesses (SatCutTape.instanceOf p))).trans
    (WeightedCutExpansion.witnesses (signed p) (pathCount compact p) (enough compact p) (signed_nonempty p)
      (signed_saturates p))

def output (compact : Bool) (p : CNF) : CutBridge.Instance :=
  if []∈p.clauses then impossible
  else if SatCutUnits.allUnits p then
    if SatCutUnits.conflict p then impossible else SatCutUnits.output p
  else general compact p

def witnesses (compact : Bool) (p : CNF) :
    WitnessEquiv (Solutions satProblem p) (Solutions CutBridge.problem (output compact p)) := by
  unfold output
  split
  · exact FiniteResolution.empty (empty_has_no_witness p ‹[]∈p.clauses›) impossible_has_no_witness
  · split
    · rename_i units
      split
      · exact FiniteResolution.empty
          (SatCutUnits.conflict_no_witness p units ‹SatCutUnits.conflict p=true›) impossible_has_no_witness
      · exact SatCutUnits.witnesses p units
    · exact generalWitnesses compact p

def sat (compact : Bool) : ParsimoniousReduction satProblem CutBridge.problem :=
  ⟨output compact,witnesses compact⟩

def three (compact : Bool) : ParsimoniousReduction NumericRoutes.threeSatProblem CutBridge.problem :=
  TypedCNF.inclusion.trans (sat compact)

end NPFormal.SatCutCompiler
