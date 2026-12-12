import ClausalPseudoBoolean
import DominationProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PseudoBooleanProbes
open Lean CSPRouteProbes PseudoBooleanBridge

def operatorText : Sense → String
  | .upper => "<="
  | .lower => ">="
  | .equal => "="

def instanceData (p : PseudoBooleanBridge.Instance) : Json :=
  let base := p.base
  Json.mkObj [
    ("n",toJson base.n), ("matrix",toJson (base.rows.map fun r => List.ofFn r.coefficient)),
    ("rhs",toJson (base.rows.map BinaryILP.Row.rhs)),
    ("bits",toJson [base.coefficientBits,base.rhsBits]),
    ("relations",toJson (List.ofFn fun i => operatorText (p.sense i)))]

def instanceFromRows (n : Nat) (rows : List (List Int × Int × Sense)) :
    PseudoBooleanBridge.Instance :=
  let data := rows.map fun (as,b,_) => (⟨fun i => as[i.val]?.getD 0,b⟩ : BinaryILP.Row n)
  let kinds := rows.map fun (_,_,kind) => kind
  ⟨BinaryILP.pack n data,fun i => kinds[i.val]?.getD .upper⟩

def ordinaryCases : List PseudoBooleanBridge.Instance := [
  instanceFromRows 0 [],
  instanceFromRows 0 [([],1,.equal)],
  instanceFromRows 1 [([1],1,.equal)],
  instanceFromRows 2 [([1,1],1,.equal)],
  instanceFromRows 2 [([1,0],1,.lower),([1,1],1,.upper)]]

def directCases : List PseudoBooleanBridge.Instance := ordinaryCases ++ [
  instanceFromRows 0 [([],0,.lower),([],-2,.upper)],
  instanceFromRows 3 [([1,1,1],1,.equal)],
  instanceFromRows 2 [([-128,7],-128,.lower),([0,-1],0,.equal),([0,0],0,.upper)],
  instanceFromRows 2 [([-(2^127),0],-(2^127),.equal)]]

def padded : BinaryILP.Instance where
  n := 0
  rows := [⟨Fin.elim0,-1⟩]
  coefficientBits := 9
  rhsBits := 17
  coefficientPositive := by decide
  rhsPositive := by decide
  coefficientsFit _ _ i := Fin.elim0 i
  rhsFit r seen := by
    rw [List.mem_singleton.mp seen]
    decide

def directILP : View BinaryILP.problem :=
  ofBoolean {NumericRouteProbes.ilp with samples :=
    NumericRouteProbes.ilp.samples ++ [show BinaryILP.problem.Instance from padded]}

def accepted (p : PseudoBooleanBridge.Instance) (w : Fin p.base.n → Bool) :
    Decidable (PseudoBooleanBridge.accepts p w) := by
  unfold PseudoBooleanBridge.accepts
  infer_instance

def pbView (cases : List PseudoBooleanBridge.Instance := ordinaryCases) : View PseudoBooleanBridge.problem :=
  ofBoolean {
    samples := cases
    width p := p.base.n
    accepts p w := @decide (PseudoBooleanBridge.accepts p w) (accepted p w)
    models p := (WitnessEquiv.refl (Fin p.base.n → Bool)).restrict _ _ (fun w => by
      letI := accepted p w
      change PseudoBooleanBridge.accepts p w ↔ decide (PseudoBooleanBridge.accepts p w)=true
      exact ⟨decide_eq_true,of_decide_eq_true⟩)
    data := instanceData }

end NPFormal.PseudoBooleanProbes
