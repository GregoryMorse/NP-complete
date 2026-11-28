import NPFormal.ExactCover.SparseCover
import NPFormal.Testing.SubsetCases
import NPFormal.Testing.WeightedRowCases
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal NPFormal.Testing.SubsetCases

private abbrev Raw := Nat × List (List Nat)

private def ilpTruth (p : BinaryILP.Instance) (w : Fin p.n → Bool) : Bool :=
  p.rows.all (fun row => decide (row.lhs w≤row.rhs))

private def profile (p : SparseCover.Instance) : Json :=
  let a := (SparseCover.sat .auto).map p
  let b := SparseCover.ilp.map p
  let sat := (List.range (2^a.n)).filter (fun i => SatSubsetSum.satTruth a (values a.n i))
  let ilp := (List.range (2^b.n)).filter (fun i => ilpTruth b (values b.n i))
  Json.mkObj [("omitted",toJson (SparseCover.omitted p)),
    ("sat",toJson [a.n,a.clauses.length,(a.clauses.map List.length).sum,ClauseCosts.width a.clauses]),
    ("ilp",toJson [b.n,b.rows.length,BinaryILP.nonzeros b,b.coefficientBits,b.rhsBits,BinaryILP.payload b]),
    ("sat_models",toJson sat),("ilp_models",toJson ilp)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected sparse cover fixtures")
  let json ← IO.FS.readFile path
  let rows ← IO.ofExcept (Json.parse json >>= fromJson? (α:=List Raw))
  let out ← IO.getStdout
  for row in rows do
    let input ← IO.ofExcept (SparseCover.fromNumericRows row.1 row.2)
    out.putStrLn (profile input).compress
  out.flush
