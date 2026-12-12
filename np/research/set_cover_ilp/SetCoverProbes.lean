import SetCoverILP
import NPFormal.Testing.ExactCoverRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SetCoverProbes
open Lean CSPRouteProbes

def instanceData (p : SetInstance) : Json := Json.mkObj [
  ("universe",toJson p.elements),("bound",toJson p.bound),
  ("sets", toJson ((List.finRange p.rows).map (fun r =>
    ((List.finRange p.elements).filter (fun e => p.incidence e r)).map Fin.val)))]

def fromRows (u : Nat) (rows : List (List Nat)) (bound : Int) : SetInstance :=
  ⟨u, rows.length, fun e r => (rows.get r).contains e.val, bound⟩

def regular : List SetInstance :=
  [fromRows 0 [] 0, fromRows 0 [[],[]] 1, fromRows 1 [] 0,
   fromRows 1 [[0],[0],[]] 2, fromRows 2 [[0],[1],[0,1]] 2,
   fromRows 3 [[0,1],[0,2],[1,2]] 2]

def boundaries : List SetInstance := regular ++
  [fromRows 1 [[0]] (-(2^127)), fromRows 0 [] (2^127), fromRows 3 [[0,2],[],[1]] 0,
   fromRows 0 [[],[],[]] 0, fromRows 3 [] 0, fromRows 1 [[0],[0],[]] 3]

def coverDecidable (p : SetInstance) (w : Fin p.rows → Bool) : Decidable (Covers p w) := by
  unfold Covers
  infer_instance

def hittingDecidable (p : SetInstance) (w : Fin p.elements → Bool) : Decidable (Hits p w) :=
  coverDecidable (transpose p) w

def coverView (samples : List SetInstance := regular) : View coverProblem := ofBoolean {
  samples := samples
  width p := p.rows
  accepts p w := @decide (Covers p w) (coverDecidable p w)
  models p := (WitnessEquiv.refl (Fin p.rows → Bool)).restrict _ _ (fun w => by
    letI := coverDecidable p w
    change Covers p w ↔ decide (Covers p w) = true
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩)
  data := instanceData }

def hittingView (samples : List SetInstance := regular) : View hittingProblem := ofBoolean {
  samples := samples
  width p := p.elements
  accepts p w := @decide (Hits p w) (hittingDecidable p w)
  models p := (WitnessEquiv.refl (Fin p.elements → Bool)).restrict _ _ (fun w => by
    letI := hittingDecidable p w
    change Hits p w ↔ decide (Hits p w) = true
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩)
  data := instanceData }

def primitive {P Q : Problem} (id : String) (p : ParsimoniousReduction P Q)
    (source : View P) (target : View Q) : IO Unit :=
  probes id (.cons p.toUniform (.identity _)) (fun _ => rfl) source target

end NPFormal.SetCoverProbes
