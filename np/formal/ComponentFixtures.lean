import NPFormal.OR5Optimality
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open NPFormal GadgetSubstitution CountCubes Lean

def rowsCode {n : Nat} (rows : Formula (Fin n)) :=
  rows.map (List.map (fun l => if l.positive then (l.var.val+1 : Int) else -(l.var.val+1 : Int)))

def normalLibrary (n : Nat) : List (List (Signed (Fin n))) :=
  (List.range (3^n)).map (fun code => (List.finRange n).filterMap (fun i =>
    match code/3^i.val%3 with
    | 0 => none | 1 => some (⟨i,true⟩ : Signed (Fin n)) | _ => some ⟨i,false⟩))

def subformula {n : Nat} (library : Formula (Fin n)) (mask : Nat) : Formula (Fin n) :=
  ((List.finRange library.length).filter (fun i => mask.testBit i.val)).map (fun i => library[i])

def emitSplit (n partition li ri : Nat) (family : String) (left right : Formula (Fin n)) : IO Unit := do
  let p := fun i : Fin n => partition.testBit i.val
  if lp : 0<SupportCompression.size p then
    if rp : 0<SupportCompression.size (fun i => !p i) then
      if hl : left.all (fun row => row.all (fun l => p l.var))=true then
        if hr : right.all (fun row => row.all (fun l => !p l.var))=true then
          let usedLeft := fun row hrow l hmem => List.all_eq_true.mp (List.all_eq_true.mp hl row hrow) l hmem
          let usedRight := fun row hrow l hmem => List.all_eq_true.mp (List.all_eq_true.mp hr row hrow) l hmem
          let lrows := SupportCompression.compress p lp left
          let rrows := SupportCompression.compress (fun i => !p i) rp right
          let eq := CNFDisjoint.modelEquiv p lp rp left right usedLeft usedRight
          let values := (List.finRange (2^n)).map (fun u =>
            let a := (BitCodes.equivalence n).decode u
            let data := [("code",toJson u.val),("accepted",toJson (evaluate .cnf (left++right) a))]
            if h : evaluate .cnf (left++right) a=true then
              let model := (⟨a,h⟩ : {a // evaluate .cnf (left++right) a=true})
              let out := eq.encode model
              Json.mkObj (data ++ [("left",toJson (BitCodes.encode _ out.1.val)),
                ("right",toJson (BitCodes.encode _ out.2.val)),("back",toJson (BitCodes.encode n (eq.decode out).val))])
            else Json.mkObj data)
          IO.println (Json.mkObj [("kind",toJson "split"),("family",toJson family),("n",toJson n),
            ("partition",toJson partition),("li",toJson li),("ri",toJson ri),
            ("left",toJson (rowsCode left)),("right",toJson (rowsCode right)),
            ("ln",toJson (SupportCompression.size p)),("rn",toJson (SupportCompression.size (fun i => !p i))),
            ("left_rows",toJson (rowsCode lrows)),("right_rows",toJson (rowsCode rrows)),
            ("left_count",toJson (count (evaluate .cnf lrows))),("right_count",toJson (count (evaluate .cnf rrows))),
            ("source_count",toJson (count (evaluate .cnf (left++right)))),("values",toJson values)]).compress

def emitCuts (n : Nat) (family : String) (a b c d : Nat) : IO Unit := do
  let p := fun i : Fin n => a.testBit i.val
  let q := fun i : Fin n => b.testBit i.val
  let r := fun i : Fin n => c.testBit i.val
  let s := fun i : Fin n => d.testBit i.val
  let cut (left right : Fin n → Bool) := FiniteRegions.card (List.finRange n) (fun i => left i && right i)
  let cuts := [cut p (fun i => q i || r i || s i),cut q (fun i => p i || r i || s i),
    cut r (fun i => p i || q i || s i),cut s (fun i => p i || q i || r i),
    cut (fun i => p i || q i) (fun i => r i || s i),
    cut (fun i => p i || r i) (fun i => q i || s i),
    cut (fun i => p i || s i) (fun i => q i || r i)]
  IO.println (Json.mkObj [("kind",toJson "cuts"),("family",toJson family),("n",toJson n),
    ("masks",toJson [a,b,c,d]),("sizes",toJson ([p,q,r,s].map (FiniteRegions.card (List.finRange n)))),
    ("union",toJson (FiniteRegions.card (List.finRange n) (fun i => p i || q i || r i || s i))),
    ("cuts",toJson cuts)]).compress

def rawWords {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => alphabet.flatMap (fun a => (rawWords alphabet k).map (a :: ·))

def main : IO Unit := do
  for n in [2,3] do
    for partition in List.range (2^n) do
      let p := fun i : Fin n => partition.testBit i.val
      let left := (normalLibrary n).filter (fun row => row.all (fun l => p l.var))
      let right := (normalLibrary n).filter (fun row => row.all (fun l => !p l.var))
      if 0<partition && partition<2^n-1 then
        for li in List.range (2^left.length) do
          for ri in List.range (2^right.length) do
            emitSplit n partition li ri "exhaustive" (subformula left li) (subformula right ri)
  let left : Formula (Fin 5) := [[⟨0,true⟩,⟨1,true⟩],[⟨1,true⟩,⟨2,true⟩]]
  let right : Formula (Fin 5) := [[⟨3,true⟩,⟨4,true⟩]]
  emitSplit 5 7 0 0 "composite-15" left right
  let rawPairs : List (Formula (Fin 4) × Formula (Fin 4)) := [
    ([[⟨0,true⟩,⟨0,true⟩],[⟨0,true⟩,⟨1,false⟩,⟨1,false⟩]],
      [[⟨2,true⟩,⟨2,true⟩],[⟨3,true⟩,⟨3,false⟩],[⟨3,true⟩,⟨3,true⟩]]),
    ([[⟨0,true⟩,⟨0,false⟩],[⟨1,true⟩,⟨1,false⟩]],[[⟨2,true⟩,⟨2,false⟩]]),
    ([[⟨0,true⟩,⟨0,true⟩],[⟨0,false⟩,⟨0,false⟩]],[[⟨2,true⟩,⟨3,true⟩]]),
    ([[]],[]),([],[])]
  for i in List.finRange rawPairs.length do
    emitSplit 4 3 i.val 0 "raw-disjoint" rawPairs[i].1 rawPairs[i].2
  for n in List.range 4 do
    let alphabet := (List.finRange n).flatMap (fun i => [⟨i,true⟩,⟨i,false⟩])
    let library := (List.range 3).flatMap (rawWords alphabet)
    if n≤2 then
      for p in List.range (2^n) do
        for a in library do
          for b in library do
            let part := fun i : Fin n => p.testBit i.val
            let eligible := decide (0<SupportCompression.size part) && decide (0<SupportCompression.size (fun i => !part i)) &&
              a.all (fun l => part l.var) && b.all (fun l => !part l.var)
            IO.println (Json.mkObj [("kind",toJson "guard"),("n",toJson n),("partition",toJson p),
              ("rows",toJson (rowsCode [a,b])),("eligible",toJson eligible)]).compress
    let masks := (List.range (2^n)).filter (fun mask => (List.finRange n).countP (fun i => mask.testBit i.val)≤2)
    for a in masks do
      for b in masks do
        for c in masks do
          for d in masks do emitCuts n "raw" a b c d
  for n in List.range 9 do
    let masks := (List.range (2^n)).filter (fun mask => (List.finRange n).countP (fun i => mask.testBit i.val)==2)
    for a in List.finRange masks.length do
      for b in List.finRange masks.length do
        if a.val≤b.val then
          for c in List.finRange masks.length do
            if b.val≤c.val then
              for d in List.finRange masks.length do
                if c.val≤d.val then emitCuts n "pairs" masks[a] masks[b] masks[c] masks[d]
  emitCuts 5 "tight" 3 6 12 24
  for r in List.range 96 do
    IO.println (Json.mkObj [("kind",toJson "residue"),("value",toJson r),("gcd",toJson (Nat.gcd 31 r))]).compress
