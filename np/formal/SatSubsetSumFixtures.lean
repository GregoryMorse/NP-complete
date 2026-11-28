import NPFormal.Numeric.SatSubsetCosts
import NPFormal.Numeric.CachedNumeric
import Lean.Data.Json
set_option autoImplicit false

open Lean NPFormal SatSubsetSum

private def words (alphabet : List Int) : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => alphabet.flatMap fun a => (words alphabet n).map fun w => a::w

private def allEight : List (List Int) :=
  (List.range 8).map fun mask =>
    (List.range 3).map fun i => if mask.testBit i then -(i+1 : Int) else (i+1 : Int)

private def cases : List (Nat × List (List Int)) :=
  let rows := [0,1,2].flatMap (words [-2,-1,1,2])
  [(0,[]),(0,[[]]),(0,[[],[]]),(1,[]),(1,[[-1],[1]])] ++
  (([] :: rows.map (fun a => [a])) ++ rows.flatMap (fun a => rows.map (fun b => [a,b]))).map (2,·) ++
  [(3,allEight),(3,allEight.take 7),(16,[]),(128,[[1,-1]])] ++
  [3,4,5,7,8,9,16,17,32,33].flatMap (fun k =>
    [(2,[List.replicate k 1,[-1,2]]),(2,[List.replicate k (-1)])])

private def literal (n : Nat) (a : Int) : Option (Literal n) :=
  if bound : a.natAbs-1<n then
    if a=0 then none else some ⟨⟨a.natAbs-1,bound⟩,decide (0<a)⟩
  else none

private def fixture (p : CNF) (rows : List (List Int)) : Json := Id.run do
  let out := CachedNumeric.sum (output p)
  let e := (witnesses p).trans (CachedNumeric.sumWitnesses (output p))
  let sources := if p.n≤8 then (List.finRange (2^p.n)).map (fun u =>
      let a := (BitCodes.equivalence p.n).decode u
      if h : satTruth p a=true then
        let v := e.encode ⟨a,(PalomarBridge.satisfied_iff_all p a).mpr h⟩
        [u.val,BitCodes.encode out.n v.val,BitCodes.encode p.n (e.decode v).val]
      else [u.val]) else []
  let targets := if out.n≤10 then (List.finRange (2^out.n)).map (fun u =>
      let w := (BitCodes.equivalence out.n).decode u
      if h : NumericILP.sumTruth out w = true then
        let a := e.decode ⟨w,h⟩
        [u.val,BitCodes.encode p.n a.val,BitCodes.encode out.n (e.encode a).val]
      else [u.val]) else []
  return Json.mkObj [
    ("n",toJson p.n),("clauses",toJson rows),
    ("items",toJson ((List.finRange out.n).map out.items)),("target",toJson out.target),
    ("item_bits",toJson out.itemBits),("target_bits",toJson out.targetBits),
    ("q",toJson (q p)),("base",toJson (PositionalDigits.base (SatDigitWitnesses.width p))),
    ("source",toJson sources),("destination",toJson targets)]

def main : IO Unit := do
  let mut rows := #[]
  for (n,clauses) in cases do
    let some parsed := clauses.mapM (fun c => c.mapM (literal n)) |
      throw (IO.userError "Malformed SAT numerical fixture")
    rows := rows.push (fixture ⟨n,parsed⟩ clauses)
  IO.println (toJson rows).compress
