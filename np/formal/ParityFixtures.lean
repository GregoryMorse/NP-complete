import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import NPFormal.ParityNative
import NPFormal.Testing.WitnessFixtures
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

open Lean NPFormal GadgetSubstitution FunctionalBlocks GuardedPrograms Testing.WitnessFixtures

structure SumCase where
  id : String
  n : Nat
  constant : Bool
  inputs : List Int
  extra : List (List Int)
  label : String
  deriving FromJson,ToJson

structure SliceCase where
  id : String
  n : Nat
  b : Nat
  clauses : List (List Int)
  label : String
  deriving FromJson,ToJson

def literal (n : Nat) (value : Int) : Except String (Signed (Fin n)) := do
  let index := value.natAbs
  if h : 0<index ∧ index≤n then return ⟨⟨index-1,by omega⟩,decide (0<value)⟩
  else throw "literal outside its declared domain"

def signed {V : Type} (index : V → Nat) (l : Signed V) : Int :=
  if l.positive then Int.ofNat (index l.var+1) else -Int.ofNat (index l.var+1)

def cnfRows (f : NPFormal.CNF) : List (List Int) :=
  f.clauses.map (List.map (fun l => if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)))

def metadata (kind : String) (base : List (String × Json)) (division : Bool) (f : NPFormal.CNF) : List (String × Json) :=
  [("kind",toJson kind)]++base++[("division",toJson division),("factor",toJson (if division then 2 else 1 : Nat)),
    ("target_n",toJson f.n),("M",toJson f.clauses.length),("L",toJson ((f.clauses.map List.length).sum)),
    ("K",toJson ((f.clauses.map List.length).foldl Nat.max 0)),("clauses",toJson (cnfRows f))]

def emitPair {A : Type} (kind : String) (base : List (String × Json)) (f : NPFormal.CNF)
    (e : WitnessEquiv A (Solutions satProblem f)) (sources : List A) (describe : A → List Bool)
    (data : A → Vector Bool f.n) (agreement : ∀ source,MemoizedPrograms.assignment (data source)=(e.encode source).val)
    (forward : Array Json) : IO Unit := do
  Testing.WitnessFixtures.emit (metadata kind base false f) f e sources
    (fun source => Json.mkObj [("bits",toJson (describe source)),("tag",Json.null)]) data agreement forward (List.range (2^f.n))
  let tagged := OrdinaryPadding.output f
  let tagData := fun source : A × Bool => MemoizedPrograms.appendTag (data source.1) source.2
  have tagAgreement : ∀ source,MemoizedPrograms.assignment (tagData source)=((OrdinaryPadding.witnesses e).encode source).val := by
    intro source
    rw [MemoizedPrograms.appendTag_assignment,agreement,OrdinaryPadding.encode_eval]
  Testing.WitnessFixtures.emit (metadata kind base true tagged) tagged (OrdinaryPadding.witnesses e)
    (sources.flatMap (fun source => [(source,false),(source,true)]))
    (fun source => Json.mkObj [("bits",toJson (describe source.1)),("tag",toJson source.2)]) tagData tagAgreement forward
    (List.range (2^tagged.n))

structure Cell (n : Nat) where
  dimension : Nat
  program : Program n dimension
  out : Signed (Fin dimension)

def entry {A : Type} (xs : List A) (index : Nat) : Except String A :=
  match xs[index]? with | some value => .ok value | none => .error "missing input"

def makeCell (c : SumCase) : Except String (Cell c.n) := do
  if c.n>3 || c.inputs.length != 3 then throw "sum fixture exceeds its finite source cap"
  if c.constant then
    let parsed ← c.inputs.mapM (literal (c.n+1))
    let a ← entry parsed 0
    let b ← entry parsed 1
    let carry ← entry parsed 2
    return ⟨c.n+3,SumBit.withFalse a b carry,SumBit.sum (n:=c.n+1)⟩
  else
    let parsed ← c.inputs.mapM (literal c.n)
    let a ← entry parsed 0
    let b ← entry parsed 1
    let carry ← entry parsed 2
    return ⟨c.n+2,SumBit.compile a b carry,SumBit.sum (n:=c.n)⟩

def emitSum (c : SumCase) : IO Unit := do
  let cell ← IO.ofExcept (makeCell c)
  let extra ← IO.ofExcept (c.extra.mapM (fun row => row.mapM (literal c.n)))
  let script := GuardedPrograms.sourceAssertions cell.program extra
  let f := GuardedPrograms.output script
  let e := MemoizedPrograms.ordinaryWitnesses script
  let sources := (FiniteModels.filterEnumeration (CanonicalColumns.columns c.n) (MemoizedPrograms.valid script)).values
  let data := fun source : {w : Fin c.n → Bool // MemoizedPrograms.valid script w=true} => MemoizedPrograms.run (program script) source.val
  have agreement : ∀ source,MemoizedPrograms.assignment (data source)=(e.encode source).val :=
    fun source => MemoizedPrograms.encode_correct script source
  let mut forward : Array Json := #[]
  for u in List.range (2^c.n) do
    let w := bits c.n u
    let image := MemoizedPrograms.run (program script) w
    forward := forward.push (Json.mkObj [("u",toJson u),("accepted",toJson (MemoizedPrograms.valid script w)),
      ("sum",toJson (cell.out.eval (MemoizedPrograms.assignment image))),("image",toJson image.toList)])
  emitPair "sum" [("case",toJson c),("out",toJson (cell.out.var.val+1))] f e sources
    (fun source => values source.val) data agreement forward

def emitCanonical : IO Unit := do
  let f := ParitySumCell.output
  let e := ParitySumCell.ordinaryWitnesses
  let data := fun source : Fin 3 → Bool => Vector.ofFn (e.encode source).val
  let mut forward : Array Json := #[]
  for u in List.range 8 do
    let source := bits 3 u
    forward := forward.push (Json.mkObj [("u",toJson u),("accepted",toJson true),
      ("image",toJson (data source).toList)])
  emitPair "canonical" [] f e (CanonicalColumns.columns 3).values values data
    (fun source => MemoizedPrograms.assignment_ofFn (e.encode source).val) forward

def emitCensus : IO Unit := do
  for mask in List.finRange 256 do
    let selected := ParityCensus.chosen mask.val
    IO.println (Json.mkObj [("kind",toJson "census"),("mask",toJson mask.val),("chosen",toJson selected),
      ("closed",toJson (ParityCensus.closed selected)),("code",toJson (ParityCensus.code selected)),
      ("true_counts",toJson ((List.finRange 4).map (fun i => (selected.filter (fun u => u.testBit i.val)).length)))]).compress

def emitSlice (c : SliceCase) : IO Unit := do
  if _within : c.b≤c.n ∧ c.n≤6 then
    let h := c.n-c.b
    let rows ← IO.ofExcept (c.clauses.mapM (fun row => row.mapM (literal (c.b+h))))
    let splitRows := FiniteCNFSlices.split (b:=c.b) (h:=h) rows
    let f := FiniteCNF.formula (c.b+h) rows
    let actual := FiniteCNF.formula (c.b+h) (FiniteCNFSlices.flatten splitRows)
    if cnfRows f != cnfRows actual then throw (IO.userError "split/flatten changed actual ordered clauses")
    let e := FiniteCNFSlices.ordinaryWitnesses splitRows
    let sources := (FiniteModels.filterEnumeration
      ((CanonicalColumns.columns c.b).product (CanonicalColumns.columns h))
      (fun pair => evaluate .cnf splitRows (Sum.elim pair.1 pair.2))).values
    let data := fun source => Vector.ofFn (e.encode source).val
    let mut restrictions : Array Json := #[]
    for v in List.range (2^h) do
      let tag := bits h v
      let full := CNFSlices.restrict tag splitRows
      let short := CNFSlices.slice tag splitRows
      restrictions := restrictions.push (Json.mkObj [("tag",toJson v),
        ("rows",toJson (full.map (List.map (signed Fin.val)))),
        ("pruned",toJson (short.map (List.map (signed Fin.val)))),
        ("truth",toJson ((List.range (2^c.b)).map (fun u => evaluate .cnf full (bits c.b u))))])
    let mut fibers : Array Json := #[]
    for u in List.range (2^c.b) do
      let w := bits c.b u
      let fe := FiniteCNFSlices.fiberWitnesses rows w
      let mut sourceRows : Array Json := #[]
      let mut targetRows : Array Json := #[]
      for v in List.range (2^h) do
        let tag := bits h v
        if accepted : evaluate .cnf splitRows (Sum.elim w tag)=true then
          let source := (⟨tag,accepted⟩ : {tag : Fin h → Bool // evaluate .cnf splitRows (Sum.elim w tag)=true})
          let image := fe.encode source
          sourceRows := sourceRows.push (Json.mkObj [("helper",toJson (values tag)),("image",toJson (values image.val)),
            ("back",toJson (values (fe.decode image).val))])
      for v in List.range (2^(c.b+h)) do
        let target := bits (c.b+h) v
        if accepted : CountedFibers.predicate rows (FiniteCNFSlices.retain c.b h) w target=true then
          let targetModel := (⟨target,accepted⟩ : CountedFibers.Models rows (FiniteCNFSlices.retain c.b h) w)
          let decoded := fe.decode targetModel
          targetRows := targetRows.push (Json.mkObj [("u",toJson v),("helper",toJson (values decoded.val)),
            ("back",toJson (values (fe.encode decoded).val))])
      fibers := fibers.push (Json.mkObj [("u",toJson u),("count",toJson (MajorityClosure.fiberCount rows
        (FiniteCNFSlices.retain c.b h) w)),("sources",Json.arr sourceRows),("targets",Json.arr targetRows)])
    let base := [("kind",toJson "slice"),("case",toJson c),("target_n",toJson actual.n),
      ("clauses",toJson (cnfRows actual)),("restrictions",Json.arr restrictions),("fibers",Json.arr fibers)]
    Testing.WitnessFixtures.emit base actual e sources
      (fun source => Json.mkObj [("boundary",toJson (values source.val.1)),("helper",toJson (values source.val.2))]) data
      (fun source => MemoizedPrograms.assignment_ofFn (e.encode source).val) #[] (List.range (2^actual.n))
  else throw (IO.userError "slice fixture exceeds its finite dimensions")

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile (args.headD "../fixtures/circuits/parity_slices.json")
  let parsed ← IO.ofExcept (Json.parse text)
  let sumData ← IO.ofExcept (parsed.getObjVal? "sum_cases")
  let sliceData ← IO.ofExcept (parsed.getObjVal? "slice_cases")
  let sums : List SumCase ← IO.ofExcept (fromJson? sumData)
  let slices : List SliceCase ← IO.ofExcept (fromJson? sliceData)
  emitCensus
  emitCanonical
  for c in sums do emitSum c
  for c in slices do emitSlice c
