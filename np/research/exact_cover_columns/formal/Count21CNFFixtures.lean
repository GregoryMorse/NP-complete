import Count21CNFWitnesses

open NPFormal NPFormal.GadgetSubstitution
open NPFormal.Count21CNFFrontier NPFormal.Count21CNFWitnesses

def signedRows {n : Nat} (rows : Formula (Fin n)) : List (List Int) :=
  rows.map (List.map (fun l =>
    let index : Int := Int.ofNat (l.var.val + 1)
    if l.positive then index else -index))

def wordMask {n : Nat} (word : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun value i => value + (if word i then 2 ^ i.val else 0)) 0

def main : IO Unit := do
  IO.println (repr (signedRows compact))
  IO.println (repr ((List.finRange 21).map (fun i => wordMask (compactCodec.encode i).val)))
  IO.println (repr (signedRows binary))
  IO.println (repr ((List.finRange 21).map (fun i => wordMask (binaryCodec.encode i).val)))
  IO.println (repr (signedRows division))
  IO.println (repr ((List.finRange 21).flatMap (fun i =>
    (List.finRange 3).map (fun j => wordMask (divisionCodec.encode (i,j)).val))))
