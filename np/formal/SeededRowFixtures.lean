import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import NPFormal.SeededRows
import NPFormal.Testing.WitnessFixtures
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

open Lean NPFormal GadgetSubstitution FunctionalBlocks GuardedPrograms Testing.WitnessFixtures

structure SeedCase where
  id : String
  n : Nat
  terms : List (Int × Nat)
  width : Nat
  bound : Nat
  label : String
  deriving FromJson,ToJson

def seedTerms (c : SeedCase) : Except String (List (WeightedWords.Term (c.n+1))) :=
  c.terms.mapM (fun pair => do
    let i := pair.1.natAbs
    if h : 0<i ∧ i≤c.n+1 then
      return (⟨⟨i-1,by omega⟩,decide (0<pair.1)⟩,pair.2)
    else throw "literal must be an existing original or false coordinate")

def seedLiteral {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def seedMetadata (c : SeedCase) (division : Bool) (f : CNF) : List (String × Json) :=
  [("case",toJson c),("division",toJson division),("factor",toJson (if division then 2 else 1 : Nat)),
   ("target_mode",toJson (if f.n≤9 then "complete" else "models")),
   ("target_n",toJson f.n),("M",toJson f.clauses.length),
   ("L",toJson ((f.clauses.map List.length).sum)),
   ("K",toJson ((f.clauses.map List.length).foldl Nat.max 0)),
   ("clauses",toJson (f.clauses.map (List.map seedLiteral)))]

def seedTargetCodes (n : Nat) (images : List Nat) : List Nat :=
  if n≤9 then List.range (2^n) else
    let positions := ((List.range (min n 4))++[n-1,n-2]++(List.range 4).map (fun i => i*n/4)).eraseDups
    ([0,2^n-1]++images++images.flatMap (fun u => positions.map (fun i => u ^^^ 2^i))).eraseDups.mergeSort
      (fun a b => decide (a≤b))

def seedEmit (c : SeedCase) : IO Unit := do
  if c.n>3 || c.width>129 || c.terms.length>3 then throw (IO.userError "fixture exceeds finite caps")
  let terms ← IO.ofExcept (seedTerms c)
  if small : c.bound<2^c.width then
    let row := SeededRows.withFalse c.width terms c.bound
    let f := GuardedPrograms.output row.script
    let e := SeededRows.ordinaryWitnesses c.width terms c.bound small
    let predicate := SeededRows.source c.width terms c.bound
    let sources : List {w : Fin c.n → Bool // predicate w=true} := (List.range (2^c.n)).filterMap
      (fun u => let w := bits c.n u; if h : predicate w=true then some ⟨w,h⟩ else none)
    let data := fun source : {w : Fin c.n → Bool // predicate w=true} =>
      MemoizedPrograms.run (program row.script) source.val
    have agreement : ∀ source,MemoizedPrograms.assignment (data source)=(e.encode source).val := by
      intro source
      exact (MemoizedPrograms.run_correct _ _).trans (SeededRows.encode_eval _ _ _ _ source).symm
    let mut forward : Array Json := #[]
    let mut images : List Nat := []
    for u in List.range (2^c.n) do
      let w := bits c.n u
      let image := MemoizedPrograms.run (program row.script) w
      let total := WeightedWords.total terms (WordCircuits.falseInput w)
      let modular := total%2^c.width
      forward := forward.push (Json.mkObj [("u",toJson u),("accepted",toJson (predicate w)),
        ("total",toJson total),("modular",toJson modular),("image",toJson image.toList)])
      images := images++[code (MemoizedPrograms.assignment image)]
    Testing.WitnessFixtures.emit (seedMetadata c false f) f e sources
      (fun source => Json.mkObj [("bits",toJson (values source.val)),("tag",Json.null)]) data agreement forward
      (seedTargetCodes f.n images)
    let tagged := OrdinaryPadding.output f
    let tagData := fun source : {w : Fin c.n → Bool // predicate w=true} × Bool =>
      MemoizedPrograms.appendTag (data source.1) source.2
    have tagAgreement : ∀ source,MemoizedPrograms.assignment (tagData source)=
        ((OrdinaryPadding.witnesses e).encode source).val := by
      intro source
      rw [MemoizedPrograms.appendTag_assignment,agreement,OrdinaryPadding.encode_eval]
      rfl
    Testing.WitnessFixtures.emit (seedMetadata c true tagged) tagged (OrdinaryPadding.witnesses e)
      (sources.flatMap (fun source => [(source,false),(source,true)]))
      (fun source => Json.mkObj [("bits",toJson (values source.1.val)),("tag",toJson source.2)])
      tagData tagAgreement forward (seedTargetCodes tagged.n (images.flatMap (fun u => [u,u+2^f.n])))
  else throw (IO.userError "bound is outside the unsigned word range")

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile (args.headD "../fixtures/circuits/seeded_rows.json")
  let parsed ← IO.ofExcept (Json.parse text)
  let entries ← IO.ofExcept (parsed.getObjVal? "cases")
  let cases : List SeedCase ← IO.ofExcept (fromJson? entries)
  for c in cases do seedEmit c
