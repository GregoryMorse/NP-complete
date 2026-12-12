import MaxSatMultiplicity
import DominationProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MaxSatProbes
open Lean CSPRouteProbes MaxSatBridge

def unweightedData (p : Threshold) : Json := Json.mkObj [
  ("cnf",NumericRouteProbes.dataCNF p.tape),("q",toJson p.minimum),("b_q",toJson (thresholdBits p))]

def weightedData (p : Weighted) : Json := Json.mkObj [
  ("cnf",NumericRouteProbes.dataCNF p.tape),("B",toJson p.budget),
  ("b_w",toJson p.weightBits),("b_B",toJson p.budgetBits),("weights",toJson (List.ofFn p.weights)),
  ("hard",toJson (List.ofFn p.hard)),("m_h",toJson (hardCount p)),("m_s",toJson (softCount p)),
  ("integer_payload_bits",toJson (weightedPayload p))]

def softDecision (p : Threshold) (w : Fin p.tape.n → Bool) : Decidable (MaxSatBridge.accepts p w) := by
  unfold MaxSatBridge.accepts
  infer_instance

def weightedDecision (p : Weighted) (w : Fin p.tape.n → Bool) : Decidable (weightedAccepts p w) := by
  unfold weightedAccepts
  infer_instance

def softView : View maxsatProblem := ofBoolean {
  samples := []
  width p := p.tape.n
  accepts p w := @decide (MaxSatBridge.accepts p w) (softDecision p w)
  models p := (WitnessEquiv.refl (Fin p.tape.n → Bool)).restrict _ _ (fun w => by
    letI := softDecision p w
    change MaxSatBridge.accepts p w ↔ decide (MaxSatBridge.accepts p w)=true
    exact ⟨decide_eq_true,of_decide_eq_true⟩)
  data := unweightedData }

def weightedView : View weightedProblem := ofBoolean {
  samples := []
  width p := p.tape.n
  accepts p w := @decide (weightedAccepts p w) (weightedDecision p w)
  models p := (WitnessEquiv.refl (Fin p.tape.n → Bool)).restrict _ _ (fun w => by
    letI := weightedDecision p w
    change weightedAccepts p w ↔ decide (weightedAccepts p w)=true
    exact ⟨decide_eq_true,of_decide_eq_true⟩)
  data := weightedData }

def duplicate : CNF := ⟨2,[[⟨0,true⟩],[⟨0,true⟩]]⟩

def duplicateUnsat : CNF := ⟨1,[[⟨0,true⟩],[⟨0,true⟩],[⟨0,false⟩],[⟨0,false⟩]]⟩

def compactSources : View satProblem := ofBoolean
  {NumericRouteProbes.sat with samples := [⟨0,[]⟩,⟨0,[[]]⟩,duplicate,duplicateUnsat]}

end NPFormal.MaxSatProbes
