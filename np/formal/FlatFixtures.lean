import NPFormal.EncodingBounds
import NPFormal.CoverChecker
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer

open NPFormal Lean

def flatVectors : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => [false,true].flatMap (fun b => (flatVectors n).map (List.cons b))

def signedWords (n : Nat) : Nat → List (List (Literal n))
  | 0 => [[]]
  | w+1 => (List.finRange n).flatMap (fun i => [false,true].flatMap (fun sign =>
      (signedWords n w).map (List.cons ⟨i,sign⟩)))

def flatSigned (l : Complexity.SAT.Literal) : Int :=
  if l.positive then Int.ofNat (l.var+1) else -Int.ofNat (l.var+1)

def flatTyped (n : Nat) (cs : List (List Int)) : NPFormal.CNF := ⟨n,cs.map (fun c =>
  c.filterMap (fun z => if h : z.natAbs-1 < n then some ⟨⟨z.natAbs-1,h⟩,decide (0 < z)⟩ else none))⟩

def flatEmit (f : NPFormal.CNF) : IO Unit := do
  let source := PalomarBridge.formula f
  let target := FlatCompiler.output f
  let inputResults := (flatVectors f.n).map (fun bits =>
    let a : Fin f.n → Bool := fun i => bits.getD i.val false
    Json.mkObj [("values",toJson bits),
      ("accepted",toJson (Complexity.SAT.evalCNF (PalomarBridge.extend a) source)),
      ("encoded_witness",toJson ((List.finRange target.1).map (FlatCompiler.encoding f a)))])
  let outputResults := (flatVectors target.1).map (fun bits =>
    Json.mkObj [("values",toJson bits),("accepted",toJson (Complexity.SAT.evalCNF (fun i => bits.getD i false) target.2))])
  IO.println (Json.mkObj [("n",toJson f.n),("source",toJson (source.map (List.map flatSigned))),
    ("target_n",toJson target.1),("target",toJson (target.2.map (List.map flatSigned))),
    ("encoding",toJson (EncodingBounds.encode (f.n,source))),
    ("target_encoding",toJson (EncodingBounds.encode target)),
    ("input_results",toJson inputResults),("output_results",toJson outputResults)]).compress

def main : IO Unit := do
  for w in List.range 6 do
    for row in signedWords 2 w do
      flatEmit ⟨2,[row]⟩
  for (n,cs) in [(0,[]),(0,[[]]),(3,[]),(3,[[]]),
      (4,[[1,2,3,1,-2],[-1,-2,3,-3,2],[4],[-4]]),
      (3,[[1,2,3,1,-2],[-1,-2,3,-3,2]]),
      (3,[[1,2,3,1,2,3,1,2]]),
      (3,[[1,2,3],[1,2,-3],[1,-2,3],[1,-2,-3],[-1,2,3],[-1,2,-3],[-1,-2,3],[-1,-2,-3]])] do
    flatEmit (flatTyped n cs)
