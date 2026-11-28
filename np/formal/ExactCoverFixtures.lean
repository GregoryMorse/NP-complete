import NPFormal.ExactCover.TableExactCover
import NPFormal.Testing.SubsetCases
import NPFormal.Testing.WeightedRowCases
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 10000

open Lean NPFormal NPFormal.Testing.SubsetCases

private abbrev RawCNF := Nat × List (List (Nat × Bool))
private abbrev RawCover := Nat × List (List Nat)

private def parse (raw : RawCNF) : Except String CNF := do
  let (n,rows) := raw
  let clauses ← rows.mapM (fun row => row.mapM (fun (i,bit) =>
    if fit : i<n then pure (⟨⟨i,fit⟩,bit⟩ : Literal n) else throw "invalid clause variable"))
  pure ⟨n,clauses⟩

private def test (p : IndexedExactCover.Instance) (w : Fin p.rows → Bool) : Decidable (IndexedExactCover.valid p w) := by
  unfold IndexedExactCover.valid
  infer_instance

private def ilpTest (p : BinaryILP.Instance) (w : Fin p.n → Bool) : Decidable (BinaryILP.accepts p w) := by
  unfold BinaryILP.accepts
  infer_instance

private def coverData (p : IndexedExactCover.Instance) : List (List Nat) :=
  (List.finRange p.rows).map (fun r => ((List.finRange p.elements).filter (p.has r)).map Fin.val)

private def clauseProfile (p : CNF) : Json :=
  let layout := TableExactCover.layout (SatIndependentSet.sourceTables p)
  let bits (choice : Fin layout.links) : Bool :=
    let o := (TableExactCover.occurrenceIds (SatIndependentSet.sourceTables p)).decode choice
    ((LocalTupleClauses.clauses p)[o.1.val]? >>= fun row => row[o.2.val]?).any Literal.positive
  let cover := SatExactCover.output p true bits
  let compact := SatExactCover.output p false bits
  let witnesses := SatExactCover.witnesses p true bits
  let forward := (List.range (2^p.n)).filterMap (fun i =>
    let w := values p.n i
    if ok : SatSubsetSum.satTruth p w=true then
      let output := witnesses.encode ⟨w,(PalomarBridge.satisfied_iff_all p w).mpr ok⟩
      some [i,BitCodes.encode cover.rows output.val,BitCodes.encode p.n (witnesses.decode output).val]
    else none)
  let reverse := if cover.rows≤11 then (List.range (2^cover.rows)).filterMap (fun i =>
    let w := values cover.rows i
    letI := test cover w
    if ok : IndexedExactCover.valid cover w then
      let output := witnesses.decode ⟨w,ok⟩
      some [i,BitCodes.encode p.n output.val,BitCodes.encode cover.rows (witnesses.encode output).val]
    else none) else []
  Json.mkObj [("cover",toJson (cover.elements,coverData cover)),
    ("compact",toJson (compact.elements,coverData compact)),
    ("incidences",toJson (IndexedExactCover.incidences cover,IndexedExactCover.incidences compact)),
    ("forward",toJson forward),("reverse",toJson reverse)]

private def ilpProfile (raw : RawCover) : Json :=
  let (u,rows) := raw
  let p : IndexedExactCover.Instance := ⟨u,rows.length,fun r e => (rows.get r).contains e.val⟩
  let q := IndexedExactCover.ilp p
  let data := q.rows.map (fun r => ((List.finRange q.n).map r.coefficient,r.rhs))
  let masks := (List.range (2^p.rows)).filter fun i => @decide (IndexedExactCover.valid p (values p.rows i)) (test p _)
  let target := (List.range (2^q.n)).filter fun i => @decide (BinaryILP.accepts q (values q.n i)) (ilpTest q _)
  Json.mkObj [("fields",toJson [q.n,q.rows.length,BinaryILP.nonzeros q,q.coefficientBits,q.rhsBits,BinaryILP.payload q]),
    ("rows",toJson data),("source",toJson masks),("target",toJson target)]

def main (args : List String) : IO Unit := do
  let [path] := args | throw (IO.userError "expected exact-cover fixtures")
  let json ← IO.FS.readFile path
  let (sat,cover) ← IO.ofExcept (Json.parse json >>= fromJson? (α:=List RawCNF × List RawCover))
  let out ← IO.getStdout
  for raw in sat do
    let p ← IO.ofExcept (parse raw)
    out.putStrLn (clauseProfile p).compress
  for raw in cover do
    out.putStrLn (ilpProfile raw).compress
  out.flush
