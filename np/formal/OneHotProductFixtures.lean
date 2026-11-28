import NPFormal.CSP.OneHotProductCNF
import NPFormal.Testing.SubsetCases
import NPFormal.Testing.WeightedRowCases
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.Testing.SubsetCases

private def signed (n : Nat) (l : Literal n) : Int :=
  let i : Int := l.index.val+1
  if l.positive then i else -i

private def profile {n r c : Nat} (g : OneHotProductRows.Rectangle n r c) : Json :=
  let q := OneHotProductCNF.output g
  let w := OneHotProductCNF.witnesses g
  let source := (List.finRange n).map fun i =>
    let out := w.encode ⟨OneHotTables.label i,OneHotTables.label_one i⟩
    [2^i.val,BitCodes.encode q.n out.val,BitCodes.encode n (w.decode out).val]
  let full := q.n≤14
  let target := if full then (List.range (2^q.n)).filterMap (fun i =>
    let v := values q.n i
    if ok : SatSubsetSum.satTruth q v=true then
      let a := w.decode ⟨v,(PalomarBridge.satisfied_iff_all q v).mpr ok⟩
      some [i,BitCodes.encode n a.val,BitCodes.encode q.n (w.encode a).val]
    else none) else []
  Json.mkObj [("clauses",toJson (q.clauses.map (List.map (signed q.n)))),
    ("size",toJson [q.n,q.clauses.length,(q.clauses.map List.length).sum,ClauseCosts.width q.clauses]),
    ("source",toJson source),("target",toJson target),("target_worlds",toJson (if full then 2^q.n else 0))]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected rectangular one-hot fixtures")
  let json ← IO.FS.readFile path
  let inputs ← IO.ofExcept (Json.parse json >>= fromJson? (α:=List (Nat × Nat × Nat)))
  let out ← IO.getStdout
  for (n,r,c) in inputs do
    if fit : n≤r*c then
      if cpos : 0<c then
        out.putStrLn (profile (⟨fit,cpos⟩ : OneHotProductRows.Rectangle n r c)).compress
      else throw (IO.userError "empty column axis")
    else throw (IO.userError "insufficient rectangle capacity")
  out.flush
