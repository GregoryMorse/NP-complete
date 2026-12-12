import MatchingTransfers
import NPFormal.Testing.ExactCoverRouteProbes
import NPFormal.Testing.SetPackingProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MatchingProbes
open Lean CSPRouteProbes MatchingPorts

def matchingData (p : Layout) (k : Int) : Json := Json.mkObj [
  ("parts",toJson [p.x,p.y,p.z]), ("bound",toJson k),
  ("triples",toJson (p.rows.map (fun (i,j,l) => [i.val,j.val,l.val])))]

def perfectView (samples : List Perfect) : View perfectProblem := ofBoolean {
  samples := samples
  width p := p.rows.length
  accepts p w := @decide (p.valid w) (perfectDecision p w)
  models p := (WitnessEquiv.refl (Fin p.rows.length → Bool)).restrict _ _ (fun w => by
    letI := perfectDecision p w
    change p.valid w ↔ decide (p.valid w)=true
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩)
  data p := matchingData p.layout p.q
}

def thresholdView (samples : List Threshold) : View thresholdProblem := ofBoolean {
  samples := samples
  width p := p.layout.rows.length
  accepts p w := @decide (thresholdValid p w) (thresholdDecision p w)
  models p := (WitnessEquiv.refl (Fin p.layout.rows.length → Bool)).restrict _ _ (fun w => by
    letI := thresholdDecision p w
    change thresholdValid p w ↔ decide (thresholdValid p w)=true
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩)
  data p := matchingData p.layout p.bound
}

def x3cData (p : UniformThreeCover.Instance) : Json := Json.mkObj [
  ("universe",toJson p.cover.elements),("sets",toJson (p.cover.rows.map (List.map Fin.val)))]

def x3cView (samples : List UniformThreeCover.Instance) : View UniformThreeCover.problem := ofBoolean {
  samples := samples
  width p := p.cover.rows.length
  accepts p w := @decide (IndexedExactCover.valid (SparseCover.indexed p.cover) w)
    (ExactCoverRouteProbes.validDecision (SparseCover.indexed p.cover) w)
  models p := (WitnessEquiv.refl (Fin p.cover.rows.length → Bool)).restrict _ _ (fun w => by
    letI := ExactCoverRouteProbes.validDecision (SparseCover.indexed p.cover) w
    change IndexedExactCover.valid (SparseCover.indexed p.cover) w ↔
      decide (IndexedExactCover.valid (SparseCover.indexed p.cover) w)=true
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩)
  data := x3cData
}

def coverOf (n : Nat) (rows : List (List (Fin n))) (balanced : 3 ∣ n)
    (uniform : rows.all (fun r => decide (r.length=3)) = true)
    (ordered : rows.all (fun r => decide (r.Pairwise (fun a b => a.val < b.val))) = true)
    (distinct : rows.Nodup) : UniformThreeCover.Instance :=
  ⟨⟨n,rows⟩,balanced,fun r h => of_decide_eq_true (List.all_eq_true.mp uniform r h),
    fun r h => of_decide_eq_true (List.all_eq_true.mp ordered r h),distinct⟩

end NPFormal.MatchingProbes
