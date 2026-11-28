import NPFormal.OR5Optimality
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open NPFormal GadgetSubstitution CountCubes CNFCubes ClauseCompatibility Lean

def encodeRows {n : Nat} (rows : Formula (Fin n)) :=
  rows.map (List.map (fun l => if l.positive then (l.var.val+1 : Int) else -(l.var.val+1 : Int)))

def normalRows (n : Nat) : List (List (Signed (Fin n))) :=
  ((List.range (3^n)).map (fun code => (List.finRange n).filterMap (fun i =>
    match code / 3^i.val % 3 with
    | 0 => none | 1 => some (⟨i,true⟩ : Signed (Fin n)) | _ => some ⟨i,false⟩))).filter (fun row => row.length≤3)

def rawWords {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => alphabet.flatMap (fun a => (rawWords alphabet k).map (a :: ·))

def emitProfile (n : Nat) (family : String) (a b c : List (Signed (Fin n))) : IO Unit := do
  let s := ClauseSignatures.signature a b c
  let rows := [a,b,c]
  let flags := [falsifiable (a++b),falsifiable (a++c),falsifiable (b++c)]
  let singles := [falsifiable a,falsifiable b,falsifiable c]
  let data := [("kind",toJson "signature"),("family",toJson family),("n",toJson n),
    ("rows",toJson (encodeRows rows)),("sizes",toJson [s.a,s.b,s.c,s.ab,s.ac,s.bc,s.t]),
    ("union",toJson (support (a++b++c))),("singles",toJson singles),("pairs",toJson flags),
    ("triple",toJson (falsifiable (a++b++c))),
    ("models",toJson (count (evaluate .cnf rows))),
    ("essential",toJson (encodeRows (essential rows))),
    ("essential_count",toJson (count (evaluate .cnf (essential rows))))]
  let data := if singles.all id then data ++ [("core_count",toJson
    (ThreeClauseSpectrum.value s.a s.b s.c s.ab s.ac s.bc s.t flags[0]! flags[1]! flags[2]!))] else data
  IO.println (Json.mkObj data).compress

def emitFree (n mask : Nat) (formula : Formula (Fin n)) : IO Unit := do
  let target := CNFFreeBit.rows formula
  let eq := CNFFreeBit.modelEquiv formula
  let values := (List.finRange (2^(n+1))).map (fun u =>
    let a := (BitCodes.equivalence (n+1)).decode u
    let data := [("code",toJson u.val),("accepted",toJson (evaluate .cnf target a))]
    if h : evaluate .cnf target a=true then
      let model := (⟨a,h⟩ : {a // evaluate .cnf target a=true})
      let out := eq.encode model
      Json.mkObj (data ++ [("source",toJson (BitCodes.encode n out.1.val)),
        ("tag",toJson out.2),("back",toJson (BitCodes.encode (n+1) (eq.decode out).val))])
    else Json.mkObj data)
  IO.println (Json.mkObj [("kind",toJson "free"),("n",toJson n),("mask",toJson mask),
    ("rows",toJson (encodeRows formula)),("target",toJson (encodeRows target)),
    ("source_count",toJson (count (evaluate .cnf formula))),
    ("target_count",toJson (count (evaluate .cnf target))),("values",toJson values)]).compress

def main : IO Unit := do
  for n in List.range 5 do
    let library := normalRows n
    for i in List.finRange library.length do
      for j in List.finRange library.length do
        if i.val≤j.val then
          for k in List.finRange library.length do
            if j.val≤k.val then emitProfile n "normalized" library[i] library[j] library[k]
    if n≤2 then
      for mask in List.range (2^library.length) do
        let formula := ((List.finRange library.length).filter (fun i => mask.testBit i.val)).map (fun i => library[i])
        emitFree n mask formula
    if n≤3 then
      let alphabet := (List.finRange n).flatMap (fun i => [⟨i,true⟩,⟨i,false⟩])
      for width in List.range 4 do
        for row in rawWords alphabet width do
          IO.println (Json.mkObj [("kind",toJson "coherence"),("n",toJson n),
            ("row",toJson (encodeRows [row]).head!),("falsifiable",toJson (falsifiable row)),
            ("counter",toJson (BitCodes.encode n (counterAssignment row)))]).compress
          emitProfile n "diagonal" row row row
  let alphabet : List (Signed (Fin 2)) := [⟨0,true⟩,⟨0,false⟩,⟨1,true⟩,⟨1,false⟩]
  let raw := (List.range 3).flatMap (rawWords alphabet)
  for a in raw do
    for b in raw do
      for c in raw do emitProfile 2 "raw" a b c
  for seed in List.range 256 do
    let row (offset : Nat) : List (Signed (Fin 9)) := (List.finRange 3).map (fun j =>
      let value := seed*(17+offset*4)+j.val*(11+offset*2)+offset*19
      ⟨⟨value%9,Nat.mod_lt _ (by decide)⟩,value.testBit (offset%3)⟩)
    emitProfile 9 "seeded" (row 0) (row 1) (row 2)
  emitProfile 9 "disjoint" [⟨0,true⟩,⟨1,true⟩,⟨2,true⟩]
    [⟨3,false⟩,⟨4,true⟩,⟨5,false⟩] [⟨6,true⟩,⟨7,false⟩,⟨8,true⟩]
  for code in List.finRange 32 do
    let a := (BitCodes.equivalence 5).decode code
    let data := [("kind",toJson "actual-source"),("code",toJson code.val),
      ("accepted",toJson (IsolatedOR5.sourceVector a))]
    if h : IsolatedOR5.sourceVector a=true then
      let model := (⟨a,h⟩ : {a // IsolatedOR5.sourceVector a=true})
      let out := OR5Optimality.actualEquivalence.encode model
      IO.println (Json.mkObj (data ++ [("image",toJson (BitCodes.encode 6 out.val)),
        ("back",toJson (BitCodes.encode 5 (OR5Optimality.actualEquivalence.decode out).val))])).compress
    else IO.println (Json.mkObj data).compress
  for code in List.finRange 128 do
    let a := (BitCodes.equivalence 7).decode code
    let data := [("kind",toJson "actual-strict"),("code",toJson code.val),
      ("accepted",toJson (evaluate .cnf IsolatedOR5.strictRows a))]
    if h : evaluate .cnf IsolatedOR5.strictRows a=true then
      let model := (⟨a,h⟩ : {a // evaluate .cnf IsolatedOR5.strictRows a=true})
      let out := OR5Optimality.actualStrictEquivalence.encode model
      IO.println (Json.mkObj (data ++ [("image",toJson (BitCodes.encode 5 out.1.val)),("tag",toJson out.2.val),
        ("back",toJson (BitCodes.encode 7 (OR5Optimality.actualStrictEquivalence.decode out).val))])).compress
    else IO.println (Json.mkObj data).compress
