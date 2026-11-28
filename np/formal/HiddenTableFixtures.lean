import NPFormal.CSP.OrderedHidden
import NPFormal.Testing.TableFixtureInput
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

open Lean NPFormal
open NPFormal.FiniteDomainTables

private def profile (p : HiddenTableLayout.sourceProblem.Instance) : Json :=
  let target := (OrderedHidden.reduction.map p).val.val
  let codec := OrderedHidden.reduction.witnesses p
  let source := (enumerate p.val).values.map fun a =>
    let b := codec.encode a
    Json.arr #[toJson (List.ofFn a.val),toJson (List.ofFn b.val),toJson (List.ofFn (codec.decode b).val)]
  let transformed := (enumerate target).values.map fun b =>
    let a := codec.decode b
    Json.arr #[toJson (List.ofFn b.val),toJson (List.ofFn a.val),toJson (List.ofFn (codec.encode a).val)]
  let layout := target.tables.map fun t => (t.scope.map Fin.val,t.tuples)
  Json.arr #[toJson (List.ofFn target.domain),toJson layout,toJson source,toJson transformed]

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected CSP fixture path")
  let source ← IO.FS.readFile input
  let cases ← IO.ofExcept (Json.parse source >>= fromJson? (α:=List TableFixtureInput.Payload))
  let out ← IO.getStdout
  for r in cases do
    let p ← IO.ofExcept (TableFixtureInput.parse r)
    out.putStrLn (profile p).compress
  out.flush
