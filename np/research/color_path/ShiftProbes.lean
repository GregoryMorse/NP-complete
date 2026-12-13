import ShiftMinimum
import NPFormal.Testing.CSPRouteProbes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace ColorPath
open NPFormal
open PaletteOR (Color bit)

open Lean

def graphView (g : ColorTableBridge.Graph) : Json :=
  toJson (g.n,g.edges.map (fun x => (x.1.val,x.2.val)))

def fixedView (q : ColorTableBridge.Precolored) : Json :=
  Json.arr #[graphView q.graph,toJson ((List.finRange q.graph.n).filterMap fun i =>
    (q.fixed i).map fun c => (i.val,c.val))]

def probe (_label : String) (p : CNF) : IO Unit := do
  let src := CSPRouteProbes.ofBoolean NumericRouteProbes.sat
  let e := pre.witnesses p
  let t := strict.witnesses p
  let r := raw.witnesses p
  let n := normalized.witnesses p
  let words := (src.models p).map (fun x =>
    let ordinary := e.encode x
    let norm := n.encode x
    let triples := (List.finRange 3).map (fun tag =>
      let y := t.decode (x,tag)
      let b := t.encode y
      Json.arr #[toJson (List.ofFn y.val),toJson (List.ofFn b.1.val),toJson b.2.val])
    let orbit := (List.finRange 6).map (fun tag =>
      let y := r.decode (x,tag)
      let b := r.encode y
      Json.arr #[toJson (List.ofFn (fun i => (y.val i).val)),toJson (List.ofFn b.1.val),toJson b.2.val])
    Json.arr #[toJson (List.ofFn x.val),toJson (List.ofFn ordinary.val),toJson (List.ofFn (e.decode ordinary).val),
      toJson triples,toJson (List.ofFn (fun i => (norm.val i).val)),toJson (List.ofFn (n.decode norm).val),
      toJson orbit])
  IO.println (Json.arr #[fixedView (pre.map p),fixedView (strict.map p),graphView (raw.map p),toJson words]).compress

end ColorPath
