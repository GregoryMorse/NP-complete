import Lean.Data.Json
import NPFormal.FunctionalBlocks
import NPFormal.HalfAdderCell
import NPFormal.HalfAdder.Catalogue4
import NPFormal.HalfAdder.Catalogue5
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal GadgetSubstitution FunctionalBlocks

inductive CellOp where
  | empty
  | half (a b : Int)
  | full (a b c : Int)

def opJson : CellOp → Json
  | .empty => Json.mkObj [("op",toJson "empty"),("inputs",toJson ([] : List Int))]
  | .half a b => Json.mkObj [("op",toJson "half"),("inputs",toJson [a,b])]
  | .full a b c => Json.mkObj [("op",toJson "full"),("inputs",toJson [a,b,c])]

def blockLiteral (n : Nat) (i : Int) : Option (Signed (Fin n)) :=
  if h : 0 < i.natAbs ∧ i.natAbs ≤ n then
    some ⟨⟨i.natAbs-1,by omega⟩,decide (0<i)⟩
  else none

def blockFormula (n : Nat) (rows : List (List Int)) : Option (Formula (Fin n)) :=
  rows.mapM (fun row => row.mapM (blockLiteral n))

def buildBlocks {n N : Nat} (p : Program n N) : List CellOp → Option (Σ M,Program n M)
  | [] => some ⟨N,p⟩
  | .empty::rest => buildBlocks (.snoc p (empty N)) rest
  | .half a b::rest => do
      let a ← blockLiteral N a
      let b ← blockLiteral N b
      buildBlocks (.snoc p (HalfAdderCell.block a b)) rest
  | .full a b c::rest => do
      let a ← blockLiteral N a
      let b ← blockLiteral N b
      let c ← blockLiteral N c
      buildBlocks (.snoc p (fullAdder a b c)) rest

def blockBits (n u : Nat) : Fin n → Bool := fun i => u/2^i.val%2==1
def blockCodes {n : Nat} (w : Fin n → Bool) : List Bool := (List.finRange n).map w
def blockInt {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def blockCases (n : Nat) : List (String × List (List Int)) := Id.run do
  let mut cases := [("empty",[]),("false",[[]])]
  if 0<n then
    let last := Int.ofNat n
    cases := cases++[("positive",[[1]]),("negative",[[-1]]),("repeat",[[1,1]]),
      ("tautology",[[1,-1,1]]),("last-positive",[[last]]),("last-negative",[[-last]])]
  if 3≤n then
    let cube := [false,true].flatMap (fun a => [false,true].flatMap (fun b =>
      [false,true].map (fun c => [if a then 1 else -1,if b then 2 else -2,if c then 3 else -3])))
    cases := cases++[("cube7",cube.take 7),("cube8",cube)]
  return cases

def emitBlockModels {A : Type} (metadata : List (String × Json)) (division : Bool)
    (f : CNF) (e : WitnessEquiv A (Solutions satProblem f)) (sources : List A)
    (describe : A → Json) : IO Unit := do
  let mut sourceRows : Array Json := #[]
  for source in sources do
    let image := e.encode source
    sourceRows := sourceRows.push (Json.mkObj [("source",describe source),
      ("image",toJson (blockCodes image.val)),("source_back",describe (e.decode image))])
  let mut targetRows : Array Json := #[]
  for u in List.range (2^f.n) do
    let w := blockBits f.n u
    let _ : Decidable (f.Satisfied w) := decidable_of_iff
      (f.clauses.all (fun row => row.any (fun l => l.eval w))=true) (PalomarBridge.satisfied_iff_all f w).symm
    let mut record := [("u",toJson u),("accepted",toJson (decide (f.Satisfied w)))]
    if good : f.Satisfied w then
      let model : Solutions satProblem f := ⟨w,good⟩
      let source := e.decode model
      record := record++[("decoded",describe source),("target_back",toJson (blockCodes (e.encode source).val))]
    targetRows := targetRows.push (Json.mkObj record)
  IO.println (Json.mkObj (metadata++[("kind",toJson "program"),("division",toJson division),
    ("target_n",toJson f.n),("clauses",toJson (f.clauses.map (List.map blockInt))),
    ("sources",Json.arr sourceRows),("targets",Json.arr targetRows)])).compress

def emitBlockBoth {A : Type} {N : Nat} (metadata : List (String × Json))
    (rows : Formula (Fin N)) (e : WitnessEquiv A {w : Fin N → Bool // evaluate .cnf rows w=true})
    (sources : Enumeration A) (describe : A → List Bool) : IO Unit := do
  emitBlockModels metadata false (FiniteCNF.formula N rows)
    (e.trans (FiniteCNF.formulaWitnesses N rows)) sources.values
    (fun a => Json.mkObj [("bits",toJson (describe a)),("tag",Json.null)])
  emitBlockModels metadata true (FiniteCNF.formula (N+1) (CNFFreeBit.rows rows))
    (taggedWitnesses rows e) (sources.values.flatMap (fun a => [(a,false),(a,true)]))
    (fun a => Json.mkObj [("bits",toJson (describe a.1)),("tag",toJson a.2)])

def emitBlockProgram (id : String) (n : Nat) (ops : List CellOp) : IO Unit := do
  let some ⟨M,first⟩ := buildBlocks (Program.nil n) (ops.take 1) | throw (IO.userError "invalid first block")
  let some ⟨N,last⟩ := buildBlocks (Program.nil M) (ops.drop 1) | throw (IO.userError "invalid remaining blocks")
  let p := Program.concat first last
  for mode in [false,true] do
    for (caseName,raw) in blockCases (if mode then N else n) do
      let metadata := [("id",toJson id),("n",toJson n),("ops",Json.arr (ops.map opJson).toArray),
        ("mode",toJson (if mode then "assert" else "frame")),("case",toJson caseName),("constraints",toJson raw)]
      if mode then
        let some extra := blockFormula N raw | throw (IO.userError "invalid target assertion")
        emitBlockBoth metadata (Program.rows p++extra) (Program.assertedWitnesses p extra)
          (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => evaluate .cnf extra (Program.eval p w)))
          (fun w => blockCodes w.val)
      else
        let some old := blockFormula n raw | throw (IO.userError "invalid source constraint")
        emitBlockBoth metadata (Program.framedRows p old) (Program.framedWitnesses p old)
          (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (fun w => evaluate .cnf old w))
          (fun w => blockCodes w.val)

def emitBlockCatalogue (n pool raw : Nat) (mask weight alias : Nat → Nat) : IO Unit := do
  for i in List.range pool do
    IO.println (Json.mkObj [("kind",toJson "catalogue"),("n",toJson n),("id",toJson i),
      ("mask",toJson (mask i)),("weight",toJson (weight i))]).compress
  for i in List.range raw do
    IO.println (Json.mkObj [("kind",toJson "alias"),("n",toJson n),("code",toJson i),
      ("representative",toJson (alias i))]).compress

def main : IO Unit := do
  emitBlockCatalogue 4 65 585 HalfAdder.Catalogue4.mask HalfAdder.Catalogue4.weight HalfAdder.Catalogue4.alias
  emitBlockCatalogue 5 131 1111 HalfAdder.Catalogue5.mask HalfAdder.Catalogue5.weight HalfAdder.Catalogue5.alias
  for n in [1,2,3] do
    for i in List.range n do
      for j in List.range n do
        for a in [Int.ofNat (i+1),-Int.ofNat (i+1)] do
          for b in [Int.ofNat (j+1),-Int.ofNat (j+1)] do
            emitBlockProgram ("half:"++toString n++":"++toString a++":"++toString b) n [.half a b]
  emitBlockProgram "nil0" 0 []
  emitBlockProgram "zero0" 0 [.empty]
  emitBlockProgram "nil2" 2 []
  emitBlockProgram "zero2" 2 [.empty]
  emitBlockProgram "half-full" 2 [.half 1 (-2),.full 3 4 (-1)]
  emitBlockProgram "full-half" 3 [.full 1 (-2) 3,.half 5 (-6)]
  emitBlockProgram "mixed" 2 [.empty,.full 1 (-1) 2,.empty,.half (-4) 5]
  emitBlockProgram "double-half" 1 [.half 1 (-1),.half 2 (-3)]
  emitBlockProgram "double-full" 1 [.full 1 1 (-1),.full 2 3 4]
