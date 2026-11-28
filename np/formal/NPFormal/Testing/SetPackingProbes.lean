import NPFormal.GraphSubset.SetPackingSizes
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

namespace NPFormal.SetPackingProbes
open Lean CSPRouteProbes NumericRouteProbes

abbrev Raw := Nat × List (List Nat) × Int

def fromRows (input : Raw) : SetPackingBridge.Instance :=
  let (u,rows,k) := input
  ⟨u,rows.length,fun v e => (rows.get v).contains e.val,k⟩

def data (p : SetPackingBridge.Instance) : Json := Json.mkObj [
  ("universe",toJson p.elements),("bound",toJson p.bound),("sets",toJson ((List.finRange p.rows).map
    (fun u => (SetPackingBridge.row p u).map Fin.val)))]

def counts (p : SetPackingBridge.Instance) : Json :=
  let q := SetPackingBridge.parameters p
  Json.mkObj [("u",toJson q.elements),("t",toJson q.rows),("I",toJson q.incidences),
    ("s_max",toJson q.largestRow),("n_empty",toJson q.emptyRows),("f_max",toJson q.largestFrequency),
    ("element_id_bits",toJson q.elementIdBits),("set_id_bits",toJson q.rowIdBits),("witness_bits",toJson q.witnessBits),
    ("k",toJson q.threshold),("b_k",toJson q.thresholdBits),("indexed_sets",toJson q.indexed),
    ("threshold_semantics",toJson (if q.atLeast then "at_least" else "at_most")),("kind",toJson "set-packing")]

def subsetCounts (p : SubsetDuality.Instance) : Json :=
  let q := SubsetBounds.parameters .independent p
  Json.mkObj [("n_v",toJson q.vertices),("m_e",toJson q.edges),("k",toJson q.threshold),
    ("b_k",toJson q.thresholdBits),("vertex_id_bits",toJson q.vertexIdBits),("witness_bits",toJson q.witnessBits),
    ("threshold_semantics",toJson (if q.atMost then "at_most" else "at_least")),("kind",toJson "independent-set")]

def validDecision (p : SetPackingBridge.Instance) (w : Fin p.rows → Bool) : Decidable (SetPackingBridge.valid p w) := by
  unfold SetPackingBridge.valid
  infer_instance

def packingView : CSPRouteProbes.View SetPackingBridge.problem := ofBoolean {
  width p := p.rows
  accepts p w := @decide (SetPackingBridge.valid p w) (validDecision p w)
  models p := (WitnessEquiv.refl (Fin p.rows → Bool)).restrict _ _ (fun w => by
    letI := validDecision p w
    change SetPackingBridge.valid p w ↔ decide (SetPackingBridge.valid p w)=true
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩)
  data := data
  samples := [(0,[],0),(0,[[],[]],2),(1,[[0],[0],[]],2),(2,[[0],[1],[0,1]],3),
    (129,[[],[128],[128]],-1)].map fromRows
}

end NPFormal.SetPackingProbes
