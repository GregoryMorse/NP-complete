import LaminarCNFPortfolio
import Lean.Data.Json

open Lean NPFormal LaminarRadix RankedCNFPortfolio

def samples (count : Nat) : List (Fin count) :=
  [0, count / 2, count - 1].filterMap fun k => if h : k < count then some ⟨k, h⟩ else none

def layoutView {d : Nat} (factor : Nat) (c : Layout d) (roundTrips : List (List Nat)) : Json :=
  let shapeKey := signature c
  let size := shape c
  Json.mkObj [
    ("factor", toJson factor), ("variables", toJson shapeKey.1), ("clauses", toJson shapeKey.2),
    ("size", toJson [size.variables, size.clauses, size.literals, size.width]),
    ("round_trips", toJson roundTrips)]

def exactView {d : Nat} (c : Layout d) : Json :=
  layoutView 1 c ((samples d).map fun r =>
    let word := c.codec.encode r
    [r.val, 0, packSum word.val, (c.codec.decode word).val, 0])

def taggedView {d : Nat} (t : Tagged d) : Json :=
  layoutView t.factor t.layout ((samples d).flatMap fun r =>
    (samples t.factor).map fun s =>
      let word := t.codec.encode (r, s)
      let inverse := t.codec.decode word
      [r.val, s.val, packSum word.val, inverse.1.val, inverse.2.val])

def portfolioView {d : Nat} (p : Portfolio d) : Json :=
  toJson (p.exactLayouts.map exactView ++ (p.taggedLayout.toList.map taggedView))

def replaySearch (count budget : Nat) : IO Unit := do
  let result := (CountRecoverySearch.choose count budget).map
    (fun c => [c.free, c.odd, c.active, c.factor])
  IO.println (toJson result).compress

def replayMenu (radices : List Nat) (budget : Nat) : IO Unit := do
  if h : radices.all (fun d => decide (0 < d)) = true then
    let live := fun d hm => of_decide_eq_true (List.all_eq_true.mp h d hm)
    IO.println (portfolioView (RankedCNFPortfolio.compile radices live budget)).compress
  else throw (IO.userError "nonpositive test radix")

def nativeExact {p : SparseCover.Instance} (plan : LaminarCNFPortfolio.Compiled p)
    (c : Layout plan.count) : Json :=
  let codec := LaminarCNFPortfolio.exactCodec plan c
  layoutView 1 c ((List.finRange plan.count).map fun r =>
    let witness := plan.rank.decode r
    let word := codec.encode witness
    [r.val, 0, packSum witness.val, packSum word.val, packSum (codec.decode word).val, 0])

def nativeTagged {p : SparseCover.Instance} (plan : LaminarCNFPortfolio.Compiled p)
    (t : Tagged plan.count) : Json :=
  let codec := LaminarCNFPortfolio.taggedCodec plan t
  layoutView t.factor t.layout ((List.finRange plan.count).flatMap fun r =>
    (List.finRange t.factor).map fun s =>
      let witness := plan.rank.decode r
      let word := codec.encode (witness, s)
      let inverse := codec.decode word
      [r.val, s.val, packSum witness.val, packSum word.val, packSum inverse.1.val, inverse.2.val])

def replayNative (elements : Nat) (rows : List (List Nat)) (budget : Nat) : IO Unit := do
  let source ← match SparseCover.fromNumericRows elements rows with
    | .error problem => throw (IO.userError problem)
    | .ok p => pure p
  let result := (LaminarCNFPortfolio.compile source budget).map fun p =>
    p.portfolio.exactLayouts.map (nativeExact p) ++ p.portfolio.taggedLayout.toList.map (nativeTagged p)
  IO.println (toJson result).compress

def main : IO Unit := do
  for d in List.range 129 do
    for budget in List.range 11 do
      replaySearch d budget
  replaySearch (21 * 2^150) 5
  replaySearch (21 * 2^150) 6
  replaySearch ((2^80 - 1) * 2^100) 10
  replaySearch (2^80 + 3) 24
  for d in List.range 128 do
    for budget in [0, 6, 9] do
      replayMenu [d+1] budget
  for radices in [[], [3,7], [7,3], [1,21,1], [3,1,7], [21,2^150]] do
    for budget in [5, 6, 7] do
      replayMenu radices budget
  let dominated : Tagged 3 := ⟨2, by decide, interval 6⟩
  IO.println (portfolioView (select [interval 3] (some dominated))).compress
  replayNative 0 [] 6
  replayNative 1 [] 6
  replayNative 2 [[0], [0,1], [1]] 6
  replayNative 2 [[0,1], [1], [], [0,1]] 6
  replayNative 2 (List.replicate 3 [0] ++ List.replicate 7 [1]) 5
  replayNative 2 (List.replicate 3 [0] ++ List.replicate 7 [1]) 6
  replayNative 2 (List.replicate 7 [0] ++ List.replicate 3 [1]) 6
  replayNative (2^512+1) [[0], [1], []] 6
