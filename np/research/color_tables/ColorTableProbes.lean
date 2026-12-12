import ColorTableBounds
import NPFormal.Testing.CSPRouteProbes

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ColorTableProbes
open Lean CSPRouteProbes ColorTableBridge

private def graph (n : Nat) (edges : List (Fin n × Fin n))
    (forward : (edges.all fun e => e.1.val < e.2.val) = true)
    (distinct : edges.Nodup) : Graph :=
  ⟨n, edges, fun e he => of_decide_eq_true (List.all_eq_true.mp forward e he), distinct⟩

private def empty : Graph := graph 0 [] rfl (by decide)
private def point : Graph := graph 1 [] rfl (by decide)
private def edge : Graph := graph 2 [(0,1)] rfl (by decide)
private def triangle : Graph := graph 3 [(0,1),(0,2),(1,2)] rfl (by decide)

private def lists (g : Graph) (palette : Fin g.n → List Nat)
    (unique : ∀ i, (palette i).Nodup) (labels : ∀ i, ((palette i).all fun c => c < 3) = true) :
    Lists :=
  ⟨g, palette, unique, fun i c found => of_decide_eq_true (List.all_eq_true.mp (labels i) c found)⟩

private def emptyLists : Lists := lists empty (fun _ => []) (by decide) (by decide)
private def emptyVertex : Lists := lists point (fun _ => []) (by decide) (by decide)
private def distinctPalettes : Lists :=
  lists edge (fun i => if i.val = 0 then [0] else [1,2]) (by decide) (by decide)
private def sameSingleton : Lists := lists edge (fun _ => [2]) (by decide) (by decide)
private def partialOverlap : Lists :=
  lists edge (fun i => if i.val = 0 then [0,2] else [1,2]) (by decide) (by decide)
private def fullTriangle : Lists := lists triangle (fun _ => [0,1,2]) (by decide) (by decide)
private def emptyEndpoint : Lists :=
  lists edge (fun i => if i.val = 0 then [] else [0,2]) (by decide) (by decide)

def graphData (g : Graph) : List (String × Json) :=
  [("n", toJson g.n), ("edges", toJson (g.edges.map (fun e => (e.1.val, e.2.val))))]

def listData (p : Lists) : Json :=
  Json.mkObj (graphData p.graph ++ [("lists", toJson (List.ofFn p.domains))])

def preData (p : Precolored) : Json :=
  Json.mkObj (graphData p.graph ++ [("fixed", toJson ((List.finRange p.graph.n).filterMap fun i =>
    (p.fixed i).map (fun c => (i.val,c.val))))])

def listView (samples : List Lists) : View listsProblem :=
  { (tableView samples (output false) ((toBinary false).witnesses)) with data := listData }

def preView (samples : List Precolored) : View precoloredProblem :=
  { (tableView samples (fun p => output false (preLists p)) ((preToBinary false).witnesses)) with
    data := preData }

private def preEmpty : Precolored := ⟨empty, fun _ => none⟩
private def preConflict : Precolored := ⟨edge, fun _ => some 2⟩
private def prePartial : Precolored := ⟨edge, fun i => if i.val = 0 then some 2 else none⟩
private def preDisjoint : Precolored := ⟨edge, fun i => if i.val = 0 then some 2 else some 1⟩
private def prePoint : Precolored := ⟨point, fun _ => none⟩
private def preTriangle : Precolored := ⟨triangle, fun _ => none⟩

def listsRoute := listView [emptyLists,emptyVertex,partialOverlap]
def preRoute := preView [preEmpty,preConflict,prePartial]

def listsDirect := listView [
  emptyLists,emptyVertex,partialOverlap,distinctPalettes,sameSingleton,fullTriangle,emptyEndpoint]
def preDirect := preView [preEmpty,preConflict,prePartial,preDisjoint,prePoint,preTriangle]

end NPFormal.ColorTableProbes
