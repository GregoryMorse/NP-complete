import NPFormal.ExactCover.IndexedExactCover
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ExactCoverRouteProbes
open Lean CSPRouteProbes IndexedExactCover

def firstSamples {P : Problem} (count : Nat) (base : View P) : View P :=
  {base with samples := base.samples.take count}

def fromRows (u : Nat) (rows : List (List Nat)) : IndexedExactCover.Instance :=
  ⟨u,rows.length,fun i e => (rows.get i).contains e.val⟩

def data (p : IndexedExactCover.Instance) : Json :=
  Json.mkObj [("universe",toJson p.elements),("sets",toJson ((List.finRange p.rows).map (fun r =>
    ((List.finRange p.elements).filter (p.has r)).map Fin.val)))]

def validDecision (p : IndexedExactCover.Instance) (w : Fin p.rows → Bool) : Decidable (IndexedExactCover.valid p w) := by
  unfold IndexedExactCover.valid
  infer_instance

def coverView : CSPRouteProbes.View IndexedExactCover.problem := ofBoolean {
  width p := p.rows
  accepts p w := @decide (IndexedExactCover.valid p w) (validDecision p w)
  models p := (WitnessEquiv.refl (Fin p.rows → Bool)).restrict _ _ (fun w => by
    letI := validDecision p w
    change IndexedExactCover.valid p w ↔ decide (IndexedExactCover.valid p w)=true
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩)
  data := data
  samples := [fromRows 0 [],fromRows 0 [[],[]],fromRows 1 [],fromRows 1 [[0],[0],[]],
    fromRows 2 [[0],[1],[0,1]],fromRows 3 [[0,1],[0,2],[1,2]]] }

end NPFormal.ExactCoverRouteProbes
