import LaminarCNFRoute
import RankedCNFMinimum
import LaminarProductCNF
import RankedProductMinimum
import Lean.Data.Json

open Lean NPFormal GadgetSubstitution LaminarRadix OrdinalBits RankedCNF

def signedId {n : Nat} (l : Signed (Fin n)) : Int :=
  let number := Int.ofNat (l.var.val + 1)
  if l.positive then number else -number

def checkWorld {n count : Nat} {formula : Formula (Fin n)}
    (codec : WitnessEquiv (Fin count) (DisjointCNF.Models formula))
    (ordinal : Nat) (fit : ordinal < 2 ^ n) : Json :=
  let word := (packedFreeCode n).decode ⟨ordinal, fit⟩
  if h : evaluate .cnf formula word = true then
    let r := codec.decode ⟨word, h⟩
    toJson [ordinal, r.val, packSum (codec.encode r).val]
  else
    toJson [ordinal]

def criticalWords {n : Nat} (formula : Formula (Fin n)) : List Json :=
  formula.map fun row =>
    let support := row.map Signed.var
    let word := FixedDecoderCNF.supportWord support
    let drops := support.map fun bit =>
      let shorter := FixedDecoderCNF.dropWord support bit
      Json.arr #[toJson bit.val, toJson (packSum shorter), toJson (evaluate .cnf formula shorter)]
    Json.arr #[toJson (packSum word), toJson (evaluate .cnf formula word), toJson drops]

def replayFormula {n count : Nat} (formula : Formula (Fin n))
    (codec : WitnessEquiv (Fin count) (DisjointCNF.Models formula)) (samples : Option (List Nat)) :
    IO Unit := do
  let ordinals := match samples with
    | none => List.range (2^n)
    | some explicit => explicit
  let mut worlds := []
  for ordinal in ordinals do
    if h : ordinal < 2^n then
      worlds := checkWorld codec ordinal h :: worlds
    else
      throw (IO.userError "sample word outside declared width")
  IO.println (Json.mkObj [
    ("variables", toJson n),
    ("clauses", toJson (formula.map (List.map signedId))),
    ("critical", toJson (criticalWords formula)),
    ("worlds", Json.arr worlds.reverse.toArray)]).compress

def replayInterval (count : Nat) (samples : Option (List Nat)) : IO Unit :=
  replayFormula (rows count)
    ((exactCode count).trans (FiniteCNF.formulaWitnesses (OrdinalBits.width count) (rows count)).symm) samples

def replayProduct (radices : List Nat) (samples : Option (List Nat)) : IO Unit := do
  if h : radices.all (fun d => decide (0 < d)) = true then
    let live := fun d hm => of_decide_eq_true (List.all_eq_true.mp h d hm)
    replayFormula (RankedProductCNF.rows radices) (RankedProductCNF.rawCode radices live) samples
  else
    throw (IO.userError "nonpositive test radix")

def replayTags (count factor : Nat) (positive : 0 < factor) : IO Unit := do
  let codec := taggedCode count factor positive
  let mut words := []
  for rank in List.finRange count do
    for tag in List.finRange factor do
      let word := codec.encode (rank, tag)
      let pair := codec.decode word
      words := [rank.val, tag.val, packSum word.val, pair.1.val, pair.2.val] :: words
  IO.println (toJson words.reverse).compress

def replayCover (elements : Nat) (incidence : List (List Nat)) (factor : Nat) : IO Unit := do
  let p ← match SparseCover.fromNumericRows elements incidence with
    | .error problem => throw (IO.userError problem)
    | .ok p => pure p
  let decision := (LaminarCNFRoute.decision p).map (fun q => [q.n, q.clauses.length])
  let mut exactWords := []
  let mut taggedWords := []
  let mut productWords := []
  let compiled := LaminarCNFRoute.compile p
  let byDigit := LaminarProductCNF.compile p
  if let some packed := compiled then
    match h : LaminarSparseRank.analyzeSparse p with
    | .infeasible =>
      if packed.1.n != 0 then throw (IO.userError "infeasible cover used target bits")
    | .ranked blocks =>
      let source := LaminarSparseRank.sparseRank p blocks h
      let code := packed.2
      for r in List.finRange (LaminarCNFRoute.count p blocks) do
        let selected := source.decode r
        let model := code.encode selected
        exactWords := [r.val, packSum selected.val, packSum model.val,
          packSum (code.decode model).val] :: exactWords
        if let some digitPlan := byDigit then
          let model := digitPlan.2.encode selected
          productWords := [r.val, packSum selected.val, packSum model.val,
            packSum (digitPlan.2.decode model).val] :: productWords
        if positive : 0 < factor then
          let tagged := LaminarCNFRoute.taggedRanked p blocks h factor positive
          for tag in List.finRange factor do
            let output := tagged.encode (selected, tag)
            let recovery := tagged.decode output
            taggedWords := [r.val, tag.val, packSum output.val, packSum recovery.1.val,
              recovery.2.val] :: taggedWords
    | _ => throw (IO.userError "cover compiler returned an unexpected target")
  IO.println (Json.mkObj [
    ("decision", toJson decision),
    ("exact", toJson (compiled.map fun packed => [packed.1.n, packed.1.clauses.length])),
    ("product", toJson (byDigit.map fun packed => [packed.1.n, packed.1.clauses.length])),
    ("witnesses", toJson exactWords.reverse),
    ("product_witnesses", toJson productWords.reverse),
    ("tagged", toJson taggedWords.reverse)]).compress

def main : IO Unit := do
  for count in List.range 129 do
    replayInterval count none
  replayInterval (2^149 + 3) (some [0, 1, 2^149 + 2, 2^149 + 3, 2^150 - 1])
  replayInterval (2^150) (some [0, 1, 2^149 + 2, 2^150 - 1])
  for count in List.range 25 do
    replayTags count 2 (by decide)
    replayTags count 3 (by decide)
    replayTags count 5 (by decide)
  replayCover 0 [] 0
  replayCover 1 [] 0
  replayCover 2 [[0], [0,1], [1]] 0
  replayCover 3 [[0,2], [1,2]] 0
  replayCover 2 [[0,1], [1], [], [0,1]] 0
  replayCover 2 (List.replicate 3 [0] ++ List.replicate 7 [1]) 3
  replayCover (2^512+1) [[0], [1], []] 0
  replayProduct [] none
  for i in List.range 4 do
    replayProduct [i+1] none
    for j in List.range 4 do
      replayProduct [i+1, j+1] none
      for k in List.range 4 do
        replayProduct [i+1, j+1, k+1] none
  replayProduct [3,7] none
  replayProduct [7,3] none
  replayProduct [1,3,1,7,1] none
  replayProduct [2^70+3,3,2^80] (some [0,1,2^70+2,2^70+3,3*2^71,2^152,2^153-1])
