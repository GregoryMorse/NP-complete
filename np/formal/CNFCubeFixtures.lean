import NPFormal.OR4Optimality
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open NPFormal GadgetSubstitution CountCubes CNFCubes Lean

def signedRows (n : Nat) : List (List (Signed (Fin n))) :=
  (List.range (3^n)).map (fun code => (List.finRange n).filterMap (fun i =>
    match code / 3^i.val % 3 with
    | 0 => none | 1 => some (⟨i,true⟩ : Signed (Fin n)) | _ => some ⟨i,false⟩))

def words {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => alphabet.flatMap (fun a => (words alphabet k).map (a :: ·))

def coded {n : Nat} (rows : Formula (Fin n)) :=
  rows.map (List.map (fun l => if l.positive then (l.var.val+1 : Int) else -(l.var.val+1 : Int)))

def truth {n : Nat} (rows : Formula (Fin n)) : List Bool :=
  (List.finRange (2^n)).map (fun code => evaluate .cnf rows ((BitCodes.equivalence n).decode code))

def emitUnit (n : Nat) (kind : String) (index : Nat) (base : Formula (Fin n)) (lit : Signed (Fin n)) : IO Unit := do
  let rows := [lit] :: base
  let target := UnitElimination.residual lit.var lit.positive rows
  let eq := UnitElimination.modelEquiv lit rows (by simp [rows])
  let outcomes := (List.finRange (2^n)).map (fun code =>
    let a := (BitCodes.equivalence n).decode code
    let basic := [("code",toJson code.val),("accepted",toJson (evaluate .cnf target a))]
    if h : evaluate .cnf target a=true then
      let model := (⟨a,h⟩ : {a // evaluate .cnf target a=true})
      let out := eq.encode model
      Json.mkObj (basic ++ [("source",toJson (BitCodes.encode n out.1.val)),
        ("tag",toJson out.2),("back",toJson (BitCodes.encode n (eq.decode out).val))])
    else Json.mkObj basic)
  IO.println (Json.mkObj [("kind",toJson "unit"),("family",toJson kind),("index",toJson index),
    ("n",toJson n),("var",toJson lit.var.val),("positive",toJson lit.positive),
    ("source",toJson (coded rows)),("target",toJson (coded target)),
    ("source_count",toJson (count (evaluate .cnf rows))),
    ("target_count",toJson (count (evaluate .cnf target))),("results",toJson outcomes)]).compress

def main : IO Unit := do
  for n in List.range 4 do
    let alphabet := (List.finRange n).flatMap (fun i => [⟨i,true⟩,⟨i,false⟩])
    for k in List.range 4 do
      for row in words alphabet k do
        IO.println (Json.mkObj [("kind",toJson "clause"),("n",toJson n),("row",toJson (coded [row]).head!),
          ("support",toJson (support row)),("rejected",toJson (count (fun a => !clause row a))),
          ("truth",toJson (truth [row]))]).compress
    for left in signedRows n do
      for right in signedRows n do
        IO.println (Json.mkObj [("kind",toJson "pair"),("n",toJson n),("rows",toJson (coded [left,right])),
          ("support",toJson (support (left++right))),
          ("models",toJson (count (evaluate .cnf [left,right])))]).compress
    if n ≤ 2 then
      let library := signedRows n
      for mask in List.range (2^library.length) do
        let base := ((List.finRange library.length).filter (fun i => mask.testBit i.val)).map (fun i => library[i])
        for lit in alphabet do emitUnit n "normalized" mask base lit
  let boundary : List (Formula (Fin 3)) := [[],[[⟨0,true⟩],[⟨0,false⟩]],
    (List.range 8).map (fun code => (List.finRange 3).map (fun i => ⟨i,code.testBit i.val⟩)),
    [[⟨0,true⟩,⟨0,false⟩],[⟨0,true⟩,⟨0,true⟩],[⟨1,true⟩,⟨1,false⟩],[⟨2,true⟩,⟨2,false⟩]]]
  for index in List.finRange boundary.length do
    for i in List.finRange 3 do
      for b in [false,true] do emitUnit 3 "boundary" index.val boundary[index] ⟨i,b⟩
  IO.println (Json.mkObj [("kind",toJson "optimum"),("variant",toJson "exact"),("n",toJson 5),
    ("rows",toJson (coded OR4Optimality.rows)),("truth",toJson (truth OR4Optimality.rows))]).compress
  IO.println (Json.mkObj [("kind",toJson "optimum"),("variant",toJson "strict"),("n",toJson 6),
    ("rows",toJson (coded OR4Optimality.strictRows)),("truth",toJson (truth OR4Optimality.strictRows))]).compress
