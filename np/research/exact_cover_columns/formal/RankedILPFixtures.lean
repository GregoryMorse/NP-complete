import LaminarILPInterval
import RankedILPMinimum
import Lean.Data.Json

open Lean NPFormal LaminarRadix

def ilpData (p : BinaryILP.Instance) : Json :=
  Json.mkObj [
    ("coefficients", toJson (p.rows.map (fun row => (List.finRange p.n).map row.coefficient))),
    ("rhs", toJson (p.rows.map BinaryILP.Row.rhs)),
    ("size", toJson [p.n, p.rows.length, BinaryILP.nonzeros p, p.coefficientBits, p.rhsBits,
      BinaryILP.payload p])]

def replayInterval (count : Nat) (samples : Option (List Nat)) : IO Unit := do
  let p := RankedILPInterval.emit count
  let codec := RankedILPInterval.code count
  let masks := match samples with
    | none => List.range (2^p.n)
    | some explicit => explicit
  let mut worlds := []
  for mask in masks do
    if fits : mask < 2^p.n then
      let word := (packedFreeCode p.n).decode ⟨mask, fits⟩
      if accepted : ILPCountBounds.truth p word = true then
        let rank := codec.decode ⟨word, accepted⟩
        worlds := [mask, rank.val, packSum (codec.encode rank).val] :: worlds
      else
        worlds := [mask] :: worlds
    else throw (IO.userError "sample word outside ILP width")
  let mut ranks := []
  if samples.isSome then
    for r in [0, 1, count/2, count-1] do
      if fit : r < count then
        let word := codec.encode ⟨r, fit⟩
        ranks := [r, packSum word.val, (codec.decode word).val] :: ranks
  IO.println (Json.mkObj [
    ("target", ilpData p), ("worlds", toJson worlds.reverse), ("ranks", toJson ranks.reverse)]).compress

def replayTagged (count factor : Nat) (positive : 0 < factor) : IO Unit := do
  let codec := RankedILPInterval.taggedCode count factor positive
  let trips := (List.finRange count).flatMap fun r =>
    (List.finRange factor).map fun s =>
      let model := codec.encode (r,s)
      let recovered := codec.decode model
      [r.val, s.val, packSum model.val, recovered.1.val, recovered.2.val]
  IO.println (Json.mkObj [
    ("target", ilpData (RankedILPInterval.emit (count*factor))), ("witnesses", toJson trips)]).compress

def replayCover (elements : Nat) (rows : List (List Nat)) (factor : Nat) : IO Unit := do
  let p ← match SparseCover.fromNumericRows elements rows with
    | .error problem => throw (IO.userError problem)
    | .ok p => pure p
  let target := LaminarILPInterval.compile p
  let decision := (LaminarILPInterval.decision p).map ilpData
  let mut witnesses := []
  let mut tags := []
  if let some selected := target then
    match h : LaminarSparseRank.analyzeSparse p with
    | .ranked blocks =>
      let source := LaminarSparseRank.sparseRank p blocks h
      for ordinal in List.finRange (LaminarCNFRoute.count p blocks) do
        let w := source.decode ordinal
        let model := selected.2.encode w
        witnesses := [ordinal.val, packSum w.val, packSum model.val,
          packSum (selected.2.decode model).val] :: witnesses
        if positive : 0 < factor then
          let tagged := LaminarILPInterval.taggedRanked p blocks h factor positive
          for s in List.finRange factor do
            let word := tagged.encode (w,s)
            let inv := tagged.decode word
            tags := [ordinal.val, s.val, packSum word.val, packSum inv.1.val, inv.2.val] :: tags
    | .infeasible => pure ()
    | .crossing => throw (IO.userError "crossing input produced an ILP")
  IO.println (Json.mkObj [
    ("target", toJson (target.map (fun result => ilpData result.1))),
    ("decision", toJson decision),
    ("witnesses", toJson witnesses.reverse), ("tags", toJson tags.reverse)]).compress

def main : IO Unit := do
  for count in List.range 129 do replayInterval count none
  replayInterval (2^150) (some [0,1,2^149,2^150-1])
  replayInterval ((2^80+3)*2^150) (some [0,1,2^150,2^230,2^231-1])
  replayInterval ((2^80-1)*2^150) (some [0,1,2^150,2^229,2^230-1])
  replayTagged 21 3 (by decide)
  replayTagged 10 3 (by decide)
  replayTagged 3 2 (by decide)
  replayTagged 5 1 (by decide)
  replayCover 0 [] 0
  replayCover 1 [] 0
  replayCover 2 [[0], [0,1], [1]] 0
  replayCover 3 [[0,2], [1,2]] 0
  replayCover 2 [[0,1], [1], [], [0,1]] 0
  replayCover 2 (List.replicate 3 [0] ++ List.replicate 7 [1]) 3
  replayCover (2^512+1) [[0], [1], []] 0
