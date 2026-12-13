import SupportRoutes
import NPFormal.Testing.TableFixtureInput
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace TableSupport
open NPFormal FiniteDomainTables FiniteRegions

open Lean

def image (p : Instance) : Json :=
  let v := ClauseTables.measure p
  Json.arr #[toJson (List.ofFn p.domain),
    toJson (p.tables.map fun t => (t.scope.map Fin.val,t.tuples)),
    toJson [v.vars,v.domain,v.constraints,v.incidence,v.tuples,v.cells]]

def probe (row : TableFixtureInput.Payload) : IO Unit := do
  let p ← IO.ofExcept (TableFixtureInput.parseTyped row)
  let r := fromFinite.2
  let e := r.plain.witnesses p
  let f := r.strict.witnesses p
  let words := (enumerate p.val.val).values
  let plain :=  words.map fun x =>
    let y := e.encode x
    toJson (List.ofFn x.val,List.ofFn y.val,List.ofFn (e.decode y).val)
  let tagged := words.flatMap fun x => (List.finRange 2).map fun i =>
    let y := f.decode (x,i)
    let w := f.encode y
    toJson (List.ofFn x.val,i.val,List.ofFn y.val,List.ofFn w.1.val,w.2.val)
  IO.println (Json.arr #[toJson (List.ofFn (live p.val.val)),image (r.plain.map p).val.val,
    toJson plain,image (r.strict.map p).val.val,toJson tagged]).compress

end TableSupport
