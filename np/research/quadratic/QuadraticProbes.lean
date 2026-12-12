import QuadraticBridge
import PseudoBooleanProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.QuadraticProbes
open Lean CSPRouteProbes QuadraticBridge

def zero (c b : Int) : Instance := ⟨0,Fin.elim0,[],c,b⟩

def pair : Term 2 := ⟨0,1,1,by decide,by decide⟩

def ordinary : List Instance := [
  zero 0 0, zero 0 (-1), ⟨2,fun _ => 0,[pair],0,0⟩]

def expanded : List Instance := ordinary ++ [
  ⟨1,fun _ => -1,[],1,0⟩,
  ⟨2,fun i => if i=0 then -1 else 0,[{pair with coefficient := 2,nonzero := by decide}],0,0⟩,
  ⟨2,fun _ => 0,[{pair with coefficient := -1,nonzero := by decide}],0,4⟩,
  ⟨3,fun _ => 0,[⟨0,1,1,by decide,by decide⟩,⟨1,2,-1,by decide,by decide⟩],0,0⟩,
  zero (2^127) (-(2^127))]

def packet (p : Instance) : Json := Json.mkObj [
  ("n",toJson p.n),("linear",toJson (List.ofFn p.linear)),
  ("quadratic",toJson (p.terms.map fun t => Json.arr #[toJson t.first.val,toJson t.second.val,toJson t.coefficient])),
  ("constant",toJson p.constant),("budget",toJson p.budget)]

def acceptDecision (p : Instance) (w : Fin p.n → Bool) : Decidable (accepts p w) := by
  unfold accepts
  infer_instance

def sourceView (cases : List Instance := ordinary) : View problem := ofBoolean {
  samples := cases
  width p := p.n
  accepts p w := @decide (accepts p w) (acceptDecision p w)
  models p := (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => by
    letI := acceptDecision p w
    change accepts p w ↔ decide (accepts p w) = true
    exact ⟨decide_eq_true,of_decide_eq_true⟩)
  data := packet }

end NPFormal.QuadraticProbes
