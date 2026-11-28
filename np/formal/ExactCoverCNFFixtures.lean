import NPFormal.ExactCover.SparseCover
import NPFormal.Testing.SubsetCases
import NPFormal.Testing.WeightedRowCases
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.Testing.SubsetCases

private abbrev Raw := Nat × List (List Nat)

private def coverTest (p : IndexedExactCover.Instance) (w : Fin p.rows → Bool) : Decidable (IndexedExactCover.valid p w) := by
  unfold IndexedExactCover.valid
  infer_instance

private def signed (n : Nat) (l : Literal n) : Int :=
  let id : Int := l.index.val+1
  if l.positive then id else -id

private def profile (p : SparseCover.Instance) (three : Bool) (mode : ExactCoverCNF.Mode) : Json :=
  let reduction := SparseCover.cnf three mode
  let q := reduction.map p
  let code := reduction.witnesses p
  let indexed := SparseCover.indexed p
  let absent := SparseCover.omitted p
  let source := (List.range (2^indexed.rows)).filterMap (fun i =>
    if absent then none else
      let w := values indexed.rows i
      letI := coverTest indexed w
      if ok : IndexedExactCover.valid indexed w then
        let v := code.encode ⟨w,ok⟩
        some [i,BitCodes.encode q.n v.val,BitCodes.encode indexed.rows (code.decode v).val]
      else none)
  let full := q.n≤12
  let target := if full then (List.range (2^q.n)).filterMap (fun i =>
    let v := values q.n i
    if ok : SatSubsetSum.satTruth q v=true then
      let w := code.decode ⟨v,(PalomarBridge.satisfied_iff_all q v).mpr ok⟩
      some [i,BitCodes.encode indexed.rows w.val,BitCodes.encode q.n (code.encode w).val]
    else none) else []
  Json.mkObj [("clauses",toJson (q.clauses.map (List.map (signed q.n)))),
    ("size",toJson [q.n,q.clauses.length,(q.clauses.map List.length).sum,ClauseCosts.width q.clauses,
      BinaryWidths.width q.n,q.n]),("source",toJson source),("target",toJson target),
    ("target_worlds",toJson (if full then 2^q.n else 0))]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected exact-cover CNF fixture path")
  let json ← IO.FS.readFile path
  let fixtures ← IO.ofExcept (Json.parse json >>= fromJson? (α:=List Raw))
  let out ← IO.getStdout
  for raw in fixtures do
    let p ← IO.ofExcept (SparseCover.fromNumericRows raw.1 raw.2)
    for width in [false,true] do
      for mode in [ExactCoverCNF.Mode.auto,.direct,.counter] do
        out.putStrLn (profile p width mode).compress
  out.flush
