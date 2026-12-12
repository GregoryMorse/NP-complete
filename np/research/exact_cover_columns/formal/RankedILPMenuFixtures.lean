import LaminarILPPortfolio
import Lean.Data.Json

open Lean NPFormal LaminarRadix RankedILPPortfolio

def samples (count : Nat) : List (Fin count) :=
  [0, count / 2, count - 1].filterMap fun k => if h : k < count then some ⟨k, h⟩ else none

def layoutView {d : Nat} (factor : Nat) (c : Layout d) (roundTrips : List (List Nat)) : Json :=
  let p := c.target
  Json.mkObj [
    ("factor", toJson factor), ("coefficients", toJson (p.rows.map
      (fun r => (List.finRange p.n).map r.coefficient))),
    ("rhs", toJson (BinaryILP.rhsData p.rows)),
    ("size", toJson (metrics.map (fun field => field p))),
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

def replayMenu (radices : List Nat) (budget : Nat) : IO Unit := do
  if h : radices.all (fun d => decide (0 < d)) = true then
    let live := fun d hm => of_decide_eq_true (List.all_eq_true.mp h d hm)
    IO.println (portfolioView (RankedILPMenu.compile radices live budget)).compress
  else throw (IO.userError "nonpositive test radix")

def replayProduct (radices : List Nat) : IO Unit := do
  if h : radices.all (fun d => decide (0 < d)) = true then
    let live := fun d hm => of_decide_eq_true (List.all_eq_true.mp h d hm)
    let c := byDigit radices live
    let worlds := (List.finRange (2^c.target.n)).map fun mask =>
      let word := (packedFreeCode c.target.n).decode mask
      if accepted : ILPCountBounds.truth c.target word = true then
        let r := c.codec.decode ⟨word, accepted⟩
        [mask.val, r.val, packSum (c.codec.encode r).val]
      else [mask.val]
    IO.println (layoutView 1 c worlds).compress
  else throw (IO.userError "nonpositive test radix")

def nativeExact {p : SparseCover.Instance} (plan : LaminarILPPortfolio.Compiled p)
    (c : Layout plan.count) : Json :=
  let codec := LaminarILPPortfolio.exactCodec plan c
  layoutView 1 c ((List.finRange plan.count).map fun r =>
    let witness := plan.rank.decode r
    let word := codec.encode witness
    [r.val, 0, packSum witness.val, packSum word.val, packSum (codec.decode word).val, 0])

def nativeTagged {p : SparseCover.Instance} (plan : LaminarILPPortfolio.Compiled p)
    (t : Tagged plan.count) : Json :=
  let codec := LaminarILPPortfolio.taggedCodec plan t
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
  let result := (LaminarILPPortfolio.compile source budget).map fun p =>
    p.portfolio.exactLayouts.map (nativeExact p) ++ p.portfolio.taggedLayout.toList.map (nativeTagged p)
  IO.println (toJson result).compress

def main : IO Unit := do
  replayProduct []
  for a in List.range 9 do
    for b in List.range 9 do
      replayProduct [a+1, b+1]
  replayProduct [8, 1, 3, 5]
  replayProduct [1, 6, 14, 1]
  for d in List.range 128 do
    for budget in [0, 6, 9] do
      replayMenu [d+1] budget
  for radices in [[], [3,7], [7,3], [1,21,1], [3,1,7], [21,2^150], [1,6,14,1], [8,1,3,5]] do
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
