import NPFormal.Testing.TableFixtureInput
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.FiniteDomainTables

private abbrev Raw := List (List Nat) × List (List Nat × List (List Nat)) × Bool

private def bits {n : Nat} (w : Fin n → Bool) : List Nat := (List.ofFn w).map Bool.toNat

private def profile (p : Instance) (normal : HiddenTableLayout.Normalized p)
    (legal : TableLabels.WellTyped p) (widthThree : Bool) : Json :=
  let q := CSPCNF.output widthThree p legal
  let codec := CSPCNF.witnesses widthThree p legal normal
  let forward := (enumerate p).values.map (fun a =>
    let b := codec.encode a
    Json.arr #[toJson (List.ofFn a.val),toJson (bits b.val),toJson (List.ofFn (codec.decode b).val)])
  let complete : Bool := decide (q.n≤12)
  let reverse := if complete then (List.range (2^q.n)).filterMap (fun u =>
    let w : Fin q.n → Bool := fun i => u.testBit i.val
    if h : (q.clauses.all fun row => row.any (fun l => l.eval w))=true then
      let b : Solutions satProblem q := ⟨w,(PalomarBridge.satisfied_iff_all q w).mpr h⟩
      let a := codec.decode b
      some (Json.arr #[toJson (bits w),toJson (List.ofFn a.val),toJson (bits (codec.encode a).val)])
    else none) else []
  let rows := q.clauses.map (List.map (fun l =>
    let v := Int.ofNat (l.index.val+1)
    if l.positive then v else -v))
  Json.arr #[toJson q.n,toJson rows,toJson forward,toJson reverse,toJson complete]

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected CSP backend fixture path")
  let source ← IO.FS.readFile input
  let cases ← IO.ofExcept (Json.parse source >>= fromJson? (α:=List Raw))
  let out ← IO.getStdout
  for (domains,tables,widthThree) in cases do
    let p ← IO.ofExcept (TableFixtureInput.parseTyped (domains,tables))
    out.putStrLn (profile p.val.val p.val.property p.property widthThree).compress
  out.flush
