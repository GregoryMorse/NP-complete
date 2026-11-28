import NPFormal
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer

open NPFormal Lean

def vectors : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => [false,true].flatMap (fun b => (vectors n).map (List.cons b))

def subsets {A : Type} : List A → List (List A)
  | [] => [[]]
  | a :: rest => let tail := subsets rest; tail ++ tail.map (List.cons a)

def smallClauses (n : Nat) : List (List (Literal n)) :=
  (List.finRange n).foldl (fun cs i => cs.flatMap
    (fun c => [c,c ++ [⟨i,false⟩],c ++ [⟨i,true⟩]])) [[]]

def signed {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val + 1) else -Int.ofNat (l.index.val + 1)

def gateTruth (name : String) (bits : List Bool) : Bool :=
  let a := bits.getD 0 false; let b := bits.getD 1 false; let z := bits.getD 2 false
  let u := bits.getD 3 false; let v := bits.getD 4 false; let w := bits.getD 5 false
  if name == "exact-one-or" then
    @decide (BooleanGadgets.exactOneOr a b z u v w) (by
      unfold BooleanGadgets.exactOneOr BooleanGadgets.exactOne; infer_instance)
  else if name == "exact-one-and" then
    @decide (BooleanGadgets.exactOneAnd a b z u v w) (by
      unfold BooleanGadgets.exactOneAnd BooleanGadgets.exactOneOr BooleanGadgets.exactOne; infer_instance)
  else if name == "exact-one-xor" then
    @decide (BooleanGadgets.exactOneXor a b z u v w) (by
      unfold BooleanGadgets.exactOneXor BooleanGadgets.exactOne; infer_instance)
  else if name == "nae-or" then
    @decide (BooleanGadgets.naeOr a b z u) (by
      unfold BooleanGadgets.naeOr BooleanGadgets.nae; infer_instance)
  else
    @decide (BooleanGadgets.naeXor a b z u v w) (by
      unfold BooleanGadgets.naeXor BooleanGadgets.nae; infer_instance)

def main : IO Unit := do
  for n in List.range 3 do
    for clauses in subsets (smallClauses n) do
      let f : CNF := ⟨n,clauses⟩
      let model := PalomarBridge.formula f
      let results := (vectors n).map (fun bits => Json.mkObj [
        ("values",toJson bits),
        ("accepted",toJson (Complexity.SAT.evalCNF (fun i => bits.getD i false) model))])
      IO.println (Json.mkObj [("kind",toJson "sat"),("n",toJson n),
        ("clauses",toJson (clauses.map (List.map signed))),
        ("encoded",toJson (Complexity.SAT.encode model)),("results",toJson results)]).compress
  for (name,width) in [("exact-one-or",6),("exact-one-and",6),
      ("exact-one-xor",6),("nae-or",4),("nae-xor",6)] do
    for bits in vectors width do
      IO.println (Json.mkObj [("kind",toJson "gate"),("name",toJson name),
        ("values",toJson bits),("accepted",toJson (gateTruth name bits))]).compress
