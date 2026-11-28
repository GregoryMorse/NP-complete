import GridCompiler
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal GridCompiler

private def parseLiteral (n : Nat) (i : Int) : Except String (Literal n) := do
  if h : 0<i.natAbs ∧ i.natAbs≤n then
    return ⟨⟨i.natAbs-1,by omega⟩,decide (0<i)⟩
  throw "invalid source literal"

private def parseInput (input : Nat × List (List Int)) : Except String CNF := do
  let rows ← input.2.mapM (fun row => row.mapM (parseLiteral input.1))
  return ⟨input.1,rows⟩

private def signedLiteral {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -(Int.ofNat (l.index.val+1))

private def describe (f : CNF) : Json := .arr #[toJson f.n,toJson (f.clauses.map (List.map signedLiteral))]

private def bits (f : CNF) (w : Solutions satProblem f) : List Bool := List.ofFn w.val

private def modelRows (f : CNF) (raw : Nat) : Option Json :=
  let x : Fin f.n → Bool := fun i => raw.testBit i.val
  if h : f.clauses.all (fun c => c.any (fun l => l.eval x))=true then
    let w : Solutions satProblem f := ⟨x,(PalomarBridge.satisfied_iff_all f x).mpr h⟩
    let z := (source f).decode w
    let dw : Solutions satProblem (decisionReduction.map f) :=
      (ordinary _).encode ⟨z.val,GridFormula.decisionStructured (signed f) z⟩
    let exact := exactReduction.witnesses f
    let strict := strictReduction.witnesses f
    let y := exact.encode w
    let lo := strict.decode (w,(0 : Fin 2))
    let hi := strict.decode (w,(1 : Fin 2))
    some (.arr #[toJson (bits f w),toJson (bits _ dw),toJson (bits _ y),
      toJson (bits f (exact.decode y)),toJson (bits _ lo),toJson (bits _ hi),
      toJson (strict.encode lo).2.val,toJson (strict.encode hi).2.val,
      toJson (bits f (strict.encode lo).1),toJson (bits f (strict.encode hi).1)])
  else none

private def fixture (f : CNF) : Json := .arr #[describe (decisionReduction.map f),
  describe (exactReduction.map f),describe (strictReduction.map f),
  toJson ((List.range (2^f.n)).filterMap (modelRows f))]

def main (args : List String) : IO Unit := do
  let [input] := args | throw (IO.userError "expected a fixture path")
  let source ← IO.FS.readFile input
  let profiles ← IO.ofExcept (Json.parse source >>= fromJson? (α:=List (Nat × List (List Int))))
  for p in profiles do
    let f ← IO.ofExcept (parseInput p)
    IO.println (fixture f).compress
