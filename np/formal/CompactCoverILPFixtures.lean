import NPFormal.ExactCover.CompactCoverILP
import NPFormal.Testing.ExactCoverRouteProbes
import NPFormal.Testing.SubsetCases
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.Testing.SubsetCases

private abbrev Raw := Nat × List (List Nat)

private def ilpTest (p : BinaryILP.Instance) (w : Fin p.n → Bool) : Decidable (BinaryILP.accepts p w) := by
  unfold BinaryILP.accepts
  infer_instance

private def profile (p : IndexedExactCover.Instance) : Json :=
  let q := CompactCoverILP.output p
  let code := CompactCoverILP.witnesses p
  let source := (List.range (2^p.rows)).filterMap (fun i =>
    let w := values p.rows i
    letI := ExactCoverRouteProbes.validDecision p w
    if ok : IndexedExactCover.valid p w then
      let v := code.encode ⟨w,ok⟩
      some [i,BitCodes.encode q.n v.val,BitCodes.encode p.rows (code.decode v).val]
    else none)
  let target := (List.range (2^q.n)).filterMap (fun i =>
    let v := values q.n i
    letI := ilpTest q v
    if ok : BinaryILP.accepts q v then
      let w := code.decode ⟨v,ok⟩
      some [i,BitCodes.encode p.rows w.val,BitCodes.encode q.n (code.encode w).val]
    else none)
  Json.mkObj [("fields",toJson [q.n,q.rows.length,BinaryILP.nonzeros q,q.coefficientBits,q.rhsBits,BinaryILP.payload q]),
    ("rows",toJson (q.rows.map (fun r => ((List.finRange q.n).map r.coefficient,r.rhs)))),
    ("source",toJson source),("target",toJson target)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected indexed incidence matrices")
  let json ← IO.FS.readFile path
  let fixtures ← IO.ofExcept (Json.parse json >>= fromJson? (α:=List Raw))
  let out ← IO.getStdout
  for (u,rows) in fixtures do
    out.putStrLn (profile (ExactCoverRouteProbes.fromRows u rows)).compress
  out.flush
