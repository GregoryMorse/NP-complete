import LaminarSparseRank
import Lean.Data.Json

open Lean NPFormal
open LaminarSupports LaminarAnalyze LaminarRank LaminarSparseRank

def booleanMask {n : Nat} (word : Fin n → Bool) : Nat :=
  (List.finRange n).foldl (fun mask i => mask + (if word i then 2^i.val else 0)) 0

def replayCase (elementCount : Nat) (rows : List (List Nat)) (samples : List Nat := []) : IO Unit := do
  let p ← match SparseCover.fromNumericRows elementCount rows with
    | .error problem => throw (IO.userError problem)
    | .ok p => pure p
  match result : analyzeSparse p with
  | .infeasible => IO.println (Json.mkObj [("status", toJson "infeasible")]).compress
  | .crossing => IO.println (Json.mkObj [("status", toJson "crossing")]).compress
  | .ranked blocks =>
    let columns := indexedColumns (SparseCover.indexed p)
    let count := sourceCount columns blocks
    let codec := sparseRank p blocks result
    let ordinals := if samples.isEmpty then List.range count else samples
    let mut witnesses := []
    for ordinal in ordinals do
      if fits : ordinal < count then
        let word := codec.decode ⟨ordinal, fits⟩
        witnesses := [ordinal, booleanMask word.val, (codec.encode word).val] :: witnesses
      else
        throw (IO.userError "sample rank outside the witness range")
    let data := Json.mkObj [
      ("status", toJson "ranked"),
      ("count", toJson count),
      ("blocks", toJson (blocks.map booleanMask)),
      ("free", toJson (booleanMask (LaminarSlots.freeB columns))),
      ("fixed_zero", toJson (booleanMask (LaminarSlots.zeroB columns blocks))),
      ("witnesses", toJson witnesses.reverse)]
    IO.println data.compress

def matrixRows (elements rows mask : Nat) : List (List Nat) :=
  (List.range rows).map fun i =>
    (List.range elements).filter (fun j => mask.testBit (i*elements+j))

def main : IO Unit := do
  for elements in List.range 4 do
    for rows in List.range 5 do
      for mask in List.range (2^(elements*rows)) do
        replayCase elements (matrixRows elements rows mask)
  replayCase 2 (List.replicate 3 [0] ++ List.replicate 7 [1])
  replayCase (2^512 + 1) [[0], [1], []]
  replayCase 0 (List.replicate 150 []) [0, 1, 2^149 + 3, 2^150 - 1]
