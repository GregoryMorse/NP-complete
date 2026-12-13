import LayerVector
import NPFormal.Testing.TableFixtureInput
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace Layered
open NPFormal FiniteDomainTables TableIncidence

open Lean

def image (q : GraphMapData.Instance) : Json :=
  let arcs {n : Nat} (e : Edges n) :=
    (HamiltonianBounds.arcs e).map fun a => (a.1.val,a.2.val)
  toJson (q.directed,q.sources,arcs q.pattern,q.targets,arcs q.host)

private def word {n m : Nat} (f : Fin n → Fin m) := List.ofFn (fun i => (f i).val)

def probe (row : TableFixtureInput.Payload) : IO Unit := do
  let p ← IO.ofExcept (TableFixtureInput.parseTyped row)
  let mode := GraphMapRelations.Mode.homomorphism
  let e := (finite mode).witnesses p
  let words := (enumerate p.val.val).values
  let views := words.map (fun x =>
    let y := e.encode x
    toJson (List.ofFn x.val,word y.val,List.ofFn (e.decode y).val))
  let count := if CSPCNF.bad p.val.val then 1 else max 1 (order (core p))
  let branches := (List.range count).map fun k =>
    let c := (twice mode k).witnesses p
    let codes := words.flatMap fun x => (List.finRange 2).map fun i =>
      let y := c.decode (x,i)
      let b := c.encode y
      toJson (word y.val,List.ofFn b.1.val,b.2.val)
    Json.arr #[image ((twice mode k).map p),toJson codes]
  IO.println (Json.arr #[image ((finite mode).map p),toJson views,toJson branches]).compress

end Layered
