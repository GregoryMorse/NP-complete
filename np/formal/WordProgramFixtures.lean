import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import NPFormal.AccumulatorRows
import NPFormal.Testing.WitnessFixtures
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

open Lean NPFormal GadgetSubstitution FunctionalBlocks GuardedPrograms Testing.WitnessFixtures

structure WordCase where
  id : String
  kind : String
  n : Nat
  constant : Bool
  left : List Int
  right : List Int
  terms : List (Int × Nat)
  width : Nat
  bound : Nat
  extra : List (List Int)
  label : String
  deriving FromJson,ToJson

def wordLiteral (n : Nat) (value : Int) : Except String (Signed (Fin n)) := do
  let index := value.natAbs
  if h : 0<index ∧ index≤n then return ⟨⟨index-1,by omega⟩,decide (0<value)⟩
  else throw "literal outside its declared domain"

def wordSigned {n : Nat} (value : Signed (Fin n)) : Int :=
  if value.positive then Int.ofNat (value.var.val+1) else -Int.ofNat (value.var.val+1)

structure WordCell (n : Nat) where
  dimension : Nat
  script : Script n dimension
  ports : List Int

def wordPairs (c : WordCase) (n : Nat) : Except String (WordCircuits.Inputs n) := do
  if c.left.length != c.width || c.right.length != c.width then throw "equal declared word lengths required"
  let left ← c.left.mapM (wordLiteral n)
  let right ← c.right.mapM (wordLiteral n)
  return left.zip right

def makeWordCell (c : WordCase) : Except String (WordCell c.n) := do
  if c.kind=="word" then
    if c.constant then
      let pairs ← wordPairs c (c.n+1)
      let compiled := ModularWords.compile pairs
      return ⟨compiled.dimension,.pure (Program.concat (WordCircuits.falsePrefix c.n) compiled.program),compiled.sums.map wordSigned⟩
    else
      let pairs ← wordPairs c c.n
      let compiled := ModularWords.compile pairs
      return ⟨compiled.dimension,.pure compiled.program,compiled.sums.map wordSigned⟩
  else if c.kind=="row" then
    if !c.constant then throw "weighted rows require the shared false prefix"
    let terms ← c.terms.mapM (fun pair => do return (← wordLiteral (c.n+1) pair.1,pair.2))
    if c.bound≥2^c.width then throw "bound outside its unsigned range"
    let row := AccumulatorRows.withFalse WordBackends.modular c.width terms c.bound
    let sum := WeightedAccumulator.compile WordBackends.modular c.width terms (helper c.n 1 0)
    return ⟨row.dimension,row.script,sum.word.map wordSigned⟩
  else throw "unknown word fixture kind"

def wordInputValue (input : List Bool) (ref : Int) : Bool :=
  input[ref.natAbs-1]?.getD false == decide (0<ref)

def wordTotal (c : WordCase) (input : List Bool) : Nat :=
  if c.kind=="word" then
    WordCircuits.value (c.left.map (wordInputValue input))+WordCircuits.value (c.right.map (wordInputValue input))
  else ((c.terms.filter (fun pair => wordInputValue input pair.1)).map Prod.snd).sum

def wordResult {n : Nat} (image : Vector Bool n) (ports : List Int) : IO Nat := do
  let mut result := 0
  for (ref,position) in ports.zipIdx do
    if 0<ref.natAbs && ref.natAbs≤n then
      if wordInputValue image.toList ref then result := result+2^position
    else throw (IO.userError "compiled port outside the actual target dimension")
  return result

def wordTargetCodes (n : Nat) (images : List Nat) : List Nat :=
  if n≤9 then List.range (2^n) else
    let positions := ((List.range (min n 4))++[n-1,n-2]++(List.range 4).map (fun i => i*n/4)).eraseDups
    ([0,2^n-1]++images++images.flatMap (fun u => positions.map (fun i => u ^^^ 2^i))).eraseDups.mergeSort
      (fun a b => decide (a≤b))

def wordMetadata (c : WordCase) (ports : List Int) (division : Bool) (f : NPFormal.CNF) : List (String × Json) :=
  [("case",toJson c),("ports",toJson ports),("division",toJson division),
    ("factor",toJson (if division then 2 else 1 : Nat)),
    ("target_mode",toJson (if f.n≤9 then "complete" else "models")),
    ("target_n",toJson f.n),("M",toJson f.clauses.length),("L",toJson ((f.clauses.map List.length).sum)),
    ("K",toJson ((f.clauses.map List.length).foldl Nat.max 0)),
    ("clauses",toJson (f.clauses.map (List.map (fun l => if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)))))]

def emitWordCase (c : WordCase) : IO Unit := do
  if c.n>3 || c.width>129 || c.terms.length>3 then throw (IO.userError "fixture exceeds finite caps")
  let cell ← IO.ofExcept (makeWordCell c)
  let extra ← IO.ofExcept (c.extra.mapM (fun row => row.mapM (wordLiteral c.n)))
  let script := sourceConstraints cell.script extra
  let f := GuardedPrograms.output script
  let e := MemoizedPrograms.ordinaryWitnesses script
  let sources := (FiniteModels.filterEnumeration (CanonicalColumns.columns c.n) (MemoizedPrograms.valid script)).values
  let data := fun source : {w : Fin c.n → Bool // MemoizedPrograms.valid script w=true} => MemoizedPrograms.run (program script) source.val
  have agreement : ∀ source,MemoizedPrograms.assignment (data source)=(e.encode source).val :=
    fun source => MemoizedPrograms.encode_correct script source
  let mut forward : Array Json := #[]
  let mut images : List Nat := []
  for u in List.range (2^c.n) do
    let w := bits c.n u
    let image := MemoizedPrograms.run (program script) w
    let input := values w ++ (if c.constant then [false] else [])
    let total := wordTotal c input
    let result ← wordResult image cell.ports
    forward := forward.push (Json.mkObj [("u",toJson u),("accepted",toJson (MemoizedPrograms.valid script w)),
      ("total",toJson total),("modular",toJson (total%2^c.width)),("result",toJson result),("image",toJson image.toList)])
    images := images++[code (MemoizedPrograms.assignment image)]
  Testing.WitnessFixtures.emit (wordMetadata c cell.ports false f) f e sources
    (fun source => Json.mkObj [("bits",toJson (values source.val)),("tag",Json.null)]) data agreement forward (wordTargetCodes f.n images)
  let tagged := OrdinaryPadding.output f
  let taggedData := fun source : {w : Fin c.n → Bool // MemoizedPrograms.valid script w=true} × Bool => MemoizedPrograms.appendTag (data source.1) source.2
  have taggedAgreement : ∀ source,MemoizedPrograms.assignment (taggedData source)=((OrdinaryPadding.witnesses e).encode source).val := by
    intro source
    rw [MemoizedPrograms.appendTag_assignment,agreement,OrdinaryPadding.encode_eval]
    rfl
  Testing.WitnessFixtures.emit (wordMetadata c cell.ports true tagged) tagged (OrdinaryPadding.witnesses e)
    (sources.flatMap (fun source => [(source,false),(source,true)]))
    (fun source => Json.mkObj [("bits",toJson (values source.1.val)),("tag",toJson source.2)])
    taggedData taggedAgreement forward (wordTargetCodes tagged.n (images.flatMap (fun u => [u,u+2^f.n])))

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile (args.headD "../fixtures/circuits/word_programs.json")
  let parsed ← IO.ofExcept (Json.parse text)
  let entries ← IO.ofExcept (parsed.getObjVal? "cases")
  let cases : List WordCase ← IO.ofExcept (fromJson? entries)
  for c in cases do emitWordCase c
