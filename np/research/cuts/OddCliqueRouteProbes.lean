import CutDivision
import CutProbes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OddCliqueRouteProbes
open Lean CSPRouteProbes ReductionRoute CutDivision

def triangle : CutBridge.Instance := ⟨3,[⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨1,2,by decide⟩],1⟩

def isolatedAnchor : CutBridge.Instance := ⟨4,[⟨1,2,by decide⟩,⟨1,3,by decide⟩,⟨2,3,by decide⟩],1⟩

def samples : List Guarded :=
  [⟨triangle,by decide,by decide⟩,⟨isolatedAnchor,by decide,by decide⟩]

def source : View guardedProblem := ofBoolean {
  samples := samples
  width p := p.base.n
  accepts p w := @decide (CutBridge.accepts p.base w) (CutProbes.decision p.base w)
  models p := (WitnessEquiv.refl (Fin p.base.n → Bool)).restrict _ _ (fun w => by
    letI := CutProbes.decision p.base w
    change CutBridge.accepts p.base w ↔ decide (CutBridge.accepts p.base w)=true
    exact ⟨decide_eq_true,of_decide_eq_true⟩)
  data p := CutProbes.packet p.base }

def collect {T : Type} (p : Guarded) (coding : WitnessEquiv T
    (Solutions guardedProblem p × Fin (CutDivision.reduction.factor p))) (word : T → Json) :
    List Json :=
  (source.models p).flatMap (fun side =>
    (List.finRange (CutDivision.reduction.factor p)).map fun tag =>
      let out := coding.decode (side,tag)
      let back := coding.encode out
      Json.arr #[source.word p side,toJson tag.val,word out,source.word p back.1,toJson back.2.val])

def probes {Q : Problem} (id : String) (route : Route guardedProblem Q)
    (coding : ∀ p, WitnessEquiv (Solutions Q (evaluate route p))
      (Solutions guardedProblem p × Fin (CutDivision.reduction.factor p))) (target : View Q) : IO Unit := do
  for p in samples do
    let q := evaluate route p
    let codec := coding p
    let capacity := target.worlds q
    let complete : Bool := decide (capacity≤256)
    let reverse := if complete then (target.models q).map (fun z =>
      let s := codec.encode z
      Json.arr #[target.word q z,source.word p s.1,toJson s.2.val,target.word q (codec.decode s)])
      else []
    IO.println (Json.mkObj [("route",toJson id),("source",source.data p),("target",target.data q),
      ("factors",toJson (factorTrace route p)),("source_worlds",toJson (source.worlds p)),
      ("target_worlds",toJson (if complete then capacity else 0)),("complete",toJson complete),
      ("forward",toJson (collect p codec (target.word q))),("reverse",toJson reverse)]).compress

end NPFormal.OddCliqueRouteProbes
