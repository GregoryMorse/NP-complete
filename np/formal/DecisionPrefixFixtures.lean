import NPFormal.DecisionPrefix
import NPFormal.BitCodes
import Lean.Data.Json
set_option autoImplicit false

open Lean NPFormal Complexity.SAT

private def signed (literal : Complexity.SAT.Literal) : Int :=
  if literal.positive then Int.ofNat (literal.var+1) else -Int.ofNat (literal.var+1)

private def letters (n : Nat) : List (NPFormal.Literal n) :=
  (List.finRange n).flatMap (fun i => [⟨i,false⟩,⟨i,true⟩])

private def words (n : Nat) : Nat → List (List (NPFormal.Literal n))
  | 0 => [[]]
  | k+1 => (letters n).flatMap (fun l => (words n k).map (List.cons l))

private def solutions (bound : Nat) (rows : Complexity.SAT.CNF) : List Nat :=
  ((List.finRange (2^bound)).filter
    (fun u => evalCNF (PalomarBridge.extend ((BitCodes.equivalence bound).decode u)) rows)).map Fin.val

private def emit (f : NPFormal.CNF) : IO Unit := do
  let raw := DecisionPrefix.output f
  let exact := FlatCompiler.output f
  let source := PalomarBridge.formula f
  let decode := fun u : Fin (2^raw.1) =>
    let w := (BitCodes.equivalence raw.1).decode u
    if valid : evalCNF (PalomarBridge.extend w) raw.2 = true then
      [u.val,BitCodes.encode f.n (DecisionPrefix.decode f ⟨w,valid⟩).val]
    else []
  IO.println (Json.mkObj [("n",toJson f.n),("source",toJson (source.map (List.map signed))),
    ("target_n",toJson raw.1),("decision_rows",toJson (raw.2.map (List.map signed))),
    ("exact_rows",toJson (exact.2.map (List.map signed))),
    ("source_models",toJson (solutions f.n source)),("exact_models",toJson (solutions exact.1 exact.2)),
    ("projections",toJson ((List.finRange (2^raw.1)).filterMap (fun u =>
      let row := decode u
      if row.isEmpty then none else some row)))]).compress

private def allEight : List (List (NPFormal.Literal 3)) :=
  (List.range 8).map (fun mask => (List.finRange 3).map (fun i => ⟨i,!(mask.testBit i.val)⟩))

def main : IO Unit := do
  for width in List.range 6 do
    for row in words 2 width do
      emit ⟨2,[row]⟩
  for clauses in [[],[[]],[[],[]]] do
    emit ⟨0,clauses⟩
  emit ⟨3,[]⟩
  emit ⟨3,allEight⟩
  emit ⟨3,allEight.take 7⟩
  emit DecisionPrefix.exampleOrFour
  emit ⟨4,[[⟨0,true⟩,⟨1,true⟩,⟨2,true⟩,⟨3,true⟩],
    [⟨0,false⟩,⟨1,false⟩,⟨2,false⟩,⟨3,false⟩]]⟩
