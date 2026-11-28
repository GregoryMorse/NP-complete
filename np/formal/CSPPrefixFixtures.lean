import NPFormal.CSP.CSPPrefixTables
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal

private def parseLiteral (n : Nat) (value : Int) : Except String (Literal n) := do
  if fit : 0<value.natAbs ∧ value.natAbs≤n then
    return ⟨⟨value.natAbs-1,by omega⟩,decide (0<value)⟩
  throw "literal outside declared universe"

private def parseInput (input : Nat × List (List Int)) : Except String CNF := do
  let rows ← input.2.mapM fun row => row.mapM (parseLiteral input.1)
  return ⟨input.1,rows⟩

private def labelWord (n code : Nat) : Fin n → Nat := fun i => if code.testBit i.val then 1 else 0

private def checkDomain (p : FiniteDomainTables.Instance) (w : Fin p.n → Nat) : Bool :=
  (List.finRange p.n).all fun i => (p.domain i).contains (w i)

private theorem domain_true (p : FiniteDomainTables.Instance) (w : Fin p.n → Nat) :
    checkDomain p w=true ↔ FiniteDomainTables.InDomains p w := by
  simp [checkDomain,FiniteDomainTables.InDomains,List.all_eq_true]

private def checkTables (p : FiniteDomainTables.Instance) (w : Fin p.n → Nat) : Bool :=
  p.tables.all fun table => table.tuples.contains (table.scope.map w)

private theorem tables_true (p : FiniteDomainTables.Instance) (w : Fin p.n → Nat) :
    checkTables p w=true ↔ FiniteDomainTables.InTables p w := by
  simp [checkTables,FiniteDomainTables.InTables,List.all_eq_true]

private def check (f : CNF) : Json := Id.run do
  let r := CSPPrefixTables.actual
  let target := r.map f
  let e := r.witnesses f
  let mut fromSource : Array Json := #[]
  for code in List.range (2^f.n) do
    let w : Fin f.n → Bool := fun i => code.testBit i.val
    if h : (f.clauses.all (fun row => row.any (fun l => l.eval w)))=true then
      let word : Solutions satProblem f := ⟨w,(PalomarBridge.satisfied_iff_all f w).mpr h⟩
      let encoded := e.encode word
      let decoded := e.decode encoded
      fromSource := fromSource.push (Json.arr #[toJson code,toJson (List.ofFn encoded.val),
        toJson (BitCodes.encode f.n decoded.val)])
  let mut fromTarget : Array Json := #[]
  for code in List.range (2^target.n) do
    let w := labelWord target.n code
    if d : checkDomain target w=true then
      if t : checkTables target w=true then
        let word : Solutions FiniteDomainTables.problem target :=
          ⟨w,(domain_true target w).mp d,(tables_true target w).mp t⟩
        let decoded := e.decode word
        let encoded := e.encode decoded
        fromTarget := fromTarget.push (Json.arr #[toJson code,
          toJson (BitCodes.encode f.n decoded.val),toJson (List.ofFn encoded.val)])
  let layout := target.tables.map fun table => Json.arr #[
    toJson (table.scope.map Fin.val),toJson table.tuples]
  return Json.arr #[toJson target.n,toJson (List.ofFn target.domain),toJson layout,
    Json.arr fromSource,Json.arr fromTarget]

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected source fixture path")
  let source ← IO.FS.readFile input
  let cases ← IO.ofExcept (Json.parse source >>= fromJson? (α:=List (Nat × List (List Int))))
  let out ← IO.getStdout
  for profile in cases do
    let formula ← IO.ofExcept (parseInput profile)
    out.putStrLn (check formula).compress
  out.flush
