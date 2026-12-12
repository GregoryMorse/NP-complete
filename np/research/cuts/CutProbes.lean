import CutBridge
import PseudoBooleanProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CutProbes
open Lean CSPRouteProbes CutBridge

def empty (k : Int) : Instance := ⟨0,[],k⟩

def edge (k : Int) : Instance := ⟨2,[⟨0,1,by decide⟩],k⟩

def ordinary : List Instance := [empty 0,empty 1,edge 0]

def direct : List Instance := ordinary ++ [
  edge 1, edge 2, ⟨1,[],0⟩, ⟨3,[⟨0,1,by decide⟩,⟨1,2,by decide⟩],1⟩,
  ⟨3,[⟨0,1,by decide⟩,⟨0,2,by decide⟩,⟨1,2,by decide⟩],2⟩,
  empty (-(2^127)), empty (2^127)]

def packet (p : Instance) : Json := Json.mkObj [
  ("n",toJson p.n),("edges",toJson (p.edges.map fun e => (e.first.val,e.second.val))),
  ("threshold",toJson p.threshold)]

def decision (p : Instance) (w : Fin p.n → Bool) : Decidable (accepts p w) := by
  unfold accepts firstFalse
  infer_instance

def sourceView (cases : List Instance := ordinary) : View problem := ofBoolean {
  samples := cases
  width p := p.n
  accepts p w := @decide (accepts p w) (decision p w)
  models p := (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => by
    letI := decision p w
    change accepts p w ↔ decide (accepts p w) = true
    exact ⟨decide_eq_true,of_decide_eq_true⟩)
  data := packet }

private def forwardWitness (p : Instance) (w : Solutions problem p) :
    Solutions BinaryILP.problem (output p false) :=
  ⟨lift p w.val,lift_accepts p false w.val w.property⟩

private def projectWitness (p : Instance) (w : Solutions BinaryILP.problem (output p false)) :
    Solutions problem p :=
  ⟨project p w.val,project_accepts p false w.val w.property⟩

def decisionProbes : IO Unit := do
  let src : View problem := sourceView direct
  let dst : View BinaryILP.problem := ofBoolean NumericRouteProbes.ilp
  for p in direct do
    let q := output p false
    let images := (src.models p).map (fun w =>
      Json.arr #[src.word p w,dst.word q (forwardWitness p w)])
    let targetWitnesses := (dst.models q).map (fun w =>
      Json.arr #[dst.word q w,src.word p (projectWitness p w)])
    IO.println (Json.mkObj [("source",src.data p),("target",dst.data q),("forward",toJson images),
      ("backward",toJson targetWitnesses)]).compress

end NPFormal.CutProbes
