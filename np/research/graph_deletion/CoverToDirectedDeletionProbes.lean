import CoverToDirectedDeletion
import NPFormal.Testing.SetPackingProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CoverToDirectedDeletionProbes
open Lean CSPRouteProbes ReductionRoute

def input (n mask : Nat) (bound : Int) : SubsetDuality.Instance :=
  ⟨Testing.SubsetCases.graph n mask,bound⟩

def targetData (t : CoverToDirectedDeletion.Instance) : Json :=
  Json.mkObj [("graph",graphData t.graph),("bound",toJson t.bound),
    ("thresholdBits",toJson (SignedWidths.width t.bound)),
    ("vertexIdBits",toJson (BinaryWidths.width (t.graph.n-1)))]

def route {P : Problem} (id : String) (path : Route P CoverToDirectedDeletion.problem)
    (one : ∀ a,(factorTrace path a).prod=1) (source : View P) : IO Unit := do
  for p in source.samples do
    let codec := exactWitnesses path p (one p)
    let pairs := (source.models p).map (fun w =>
      let out := codec.encode w
      Json.arr #[source.word p w,toJson (BitCodes.encode _ out.val),source.word p (codec.decode out)])
    IO.println (Json.mkObj [("id",toJson id),("source",source.data p),("target",targetData (evaluate path p)),
      ("factors",toJson (factorTrace path p)),("witnesses",toJson pairs)]).compress

def direct (cases : List SubsetDuality.Instance) : IO Unit :=
  route "GD01" (.cons CoverToDirectedDeletion.reduction.toUniform (.identity _))
    (fun _ => rfl) {subsetView .cover with samples := cases}

end NPFormal.CoverToDirectedDeletionProbes
