import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import NPFormal.ModularILPCosts
import NPFormal.Testing.WitnessFixtures
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

open Lean NPFormal GadgetSubstitution FunctionalBlocks GuardedPrograms Testing.WitnessFixtures

structure ILPCase where
  id : String
  n : Nat
  matrix : List (List Int)
  rhs : List Int
  label : String
  scope : String
  deriving FromJson,ToJson

def ipInstance (c : ILPCase) : Except String BinaryILP.Instance := do
  if c.scope=="cost" then
    if !c.matrix.isEmpty || !c.rhs.isEmpty then throw "cost-only huge headers require no rows"
  else if c.scope !="auto" || c.n>6 then throw "unknown scope or source enumeration above six bits"
  if c.matrix.length !=c.rhs.length then throw "matrix/RHS length mismatch"
  if !(c.matrix.all (fun row => row.length==c.n)) then throw "coefficient row width mismatch"
  let rows := (c.matrix.zip c.rhs).map (fun pair =>
    (⟨fun i => pair.1.getD i.val 0,pair.2⟩ : BinaryILP.Row c.n))
  return BinaryILP.pack c.n rows

def ipLiteral {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def ipSigned {n : Nat} (l : Signed (Fin n)) : Int :=
  if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)

def ipClass : ClausalFrontend.RowKind → String
  | .vacuous => "vacuous" | .impossible => "impossible" | .clause => "clause" | .arithmetic => "arithmetic"

def ipBackend (prefer : Bool) : RowBackends.Backend :=
  if prefer then RowBackends.modular else RowBackends.reference

def ipRow {n : Nat} (prefer : Bool) (r : BinaryILP.Row n) : Json := Id.run do
  let classification := ipClass (ClausalFrontend.classify r)
  let kind := if classification=="vacuous" || classification=="impossible" || prefer then classification else "arithmetic"
  let width := ArithmeticRow.bitCount r
  let bound := ArithmeticRow.normalizedBound r
  let zeros := if 0≤bound ∧ bound<Int.ofNat (2^width) then
    ConstantComparison.zeroDigits width bound.toNat else 0
  return Json.mkObj [("degree",toJson (RowClauseBridge.degree r)),
    ("total_weight",toJson (ClausalFrontend.totalWeight r)),("normalized_bound",toJson bound),
    ("light_weight",toJson (WeightedClause.lightMass (List.finRange n) (RowClauseBridge.weights r) (RowClauseBridge.degree r).toNat)),
    ("classification",toJson classification),("kind",toJson kind),("q",toJson (BinaryILP.rowNonzeros r)),
    ("width",toJson width),("clause",toJson (if kind=="clause" then (ILPFrontend.clause r).map ipSigned else [])),
    ("bound",toJson bound.toNat),("zeros",toJson zeros)]

def ipMetadata (c : ILPCase) (p : BinaryILP.Instance) (prefer three division : Bool) (f : CNF) : List (String × Json) :=
  let impossible := ClausalFrontend.anyImpossible p
  let pieces := ILPFrontend.pieces prefer p
  let totals : HybridCompiler.Totals := if impossible then {} else HybridCompiler.totals three pieces
  let modular : ModularILPCosts.Totals := if impossible then {} else ModularILPCosts.totals three pieces
  let delta := if impossible then 0 else HybridCompiler.constant pieces
  [("case",toJson c),("prefer_direct",toJson prefer),("width_three",toJson three),("division",toJson division),
   ("factor",toJson (if division then 2 else 1 : Nat)),
   ("target_mode",toJson (if c.scope=="cost" then "cost" else if f.n≤10 then "complete" else "models")),
   ("source_coefficient_bits",toJson p.coefficientBits),("source_rhs_bits",toJson p.rhsBits),
   ("impossible",toJson impossible),("row_info",toJson (p.rows.map (ipRow prefer))),
   ("row_backend",toJson (if prefer then "modular" else "reference")),
   ("delta",toJson delta),("A",toJson (if prefer then modular.addedBits else totals.weightedBits)),
   ("T",toJson (if prefer then modular.additions else 0)),("G",toJson totals.comparisonGates),
   ("Z",toJson totals.zeroChecks),("C",toJson totals.clauseCount),("H",toJson totals.clauseLiterals),
   ("S",toJson totals.prefixHelpers),("target_n",toJson f.n),("M",toJson f.clauses.length),
   ("L",toJson ((f.clauses.map List.length).sum)),("K",toJson ((f.clauses.map List.length).foldl Nat.max 0)),
   ("id_bits",toJson (BinaryWidths.width f.n)),("witness_bits",toJson f.n),
   ("clauses",toJson (f.clauses.map (List.map ipLiteral)))]

def ipTargetCodes (n : Nat) (images : List Nat) : List Nat :=
  if n≤10 then List.range (2^n) else
    let positions := ((List.range (min n 6))++[0,n-1,n-2]++(List.range 8).map (fun i => i*n/8)).eraseDups
    ([0,2^n-1]++images++images.flatMap (fun u => positions.map (fun i => u ^^^ 2^i))).eraseDups.mergeSort
      (fun a b => decide (a≤b))

def ipEmitPair {A : Type} (c : ILPCase) (p : BinaryILP.Instance) (prefer three : Bool) (f : CNF)
    (e : WitnessEquiv A (Solutions satProblem f)) (sources : List A) (describe : A → List Bool)
    (data : A → Vector Bool f.n)
    (agreement : ∀ source,MemoizedPrograms.assignment (data source)=(e.encode source).val)
    (forward : Array Json) (images : List Nat) : IO Unit := do
  Testing.WitnessFixtures.emit (ipMetadata c p prefer three false f) f e sources
    (fun source => Json.mkObj [("bits",toJson (describe source)),("tag",Json.null)]) data agreement forward
    (ipTargetCodes f.n images)
  let tagged := OrdinaryPadding.output f
  let tagData := fun source : A × Bool => MemoizedPrograms.appendTag (data source.1) source.2
  have tagAgreement : ∀ source : A × Bool,MemoizedPrograms.assignment (tagData source)=
      ((OrdinaryPadding.witnesses e).encode source).val := by
    intro source
    rw [MemoizedPrograms.appendTag_assignment,agreement,OrdinaryPadding.encode_eval]
  Testing.WitnessFixtures.emit (ipMetadata c p prefer three true tagged) tagged (OrdinaryPadding.witnesses e)
    (sources.flatMap (fun source => [(source,false),(source,true)]))
    (fun source => Json.mkObj [("bits",toJson (describe source.1)),("tag",toJson source.2)]) tagData tagAgreement forward
    (ipTargetCodes tagged.n (images.flatMap (fun u => [u,u+2^f.n])))

def ipEmit (c : ILPCase) (prefer three : Bool) : IO Unit := do
  let p ← IO.ofExcept (ipInstance c)
  if c.scope=="cost" then
    let raw := ILPBackend.output (ipBackend prefer) prefer three p
    for division in [false,true] do
      let f := if division then OrdinaryPadding.output raw else raw
      IO.println (Json.mkObj (ipMetadata c p prefer three division f++
        [("forward",Json.arr #[]),("sources",Json.arr #[]),("targets",Json.arr #[])])).compress
    return
  let sourceModels := (ILPCountBounds.modelEnumeration p).values
  let mut forward : Array Json := #[]
  let mut images : List Nat := []
  if _impossible : ClausalFrontend.anyImpossible p=true then
    let f := ILPBackend.output (ipBackend prefer) prefer three p
    let e := ILPBackend.witnesses (ipBackend prefer) prefer three p
    for u in List.range (2^p.n) do
      forward := forward.push (Json.mkObj [("u",toJson u),("accepted",toJson false)])
    ipEmitPair c p prefer three f e sourceModels (fun source => values source.val)
      (fun source => Vector.ofFn (e.encode source).val) (fun _ => MemoizedPrograms.assignment_ofFn _) forward []
  else
    let state := HybridBackend.compile (ipBackend prefer) three (ILPFrontend.pieces prefer p)
    let f := HybridBackend.output (ipBackend prefer) three (ILPFrontend.pieces prefer p)
    let e := ILPBackend.regularWitnesses (ipBackend prefer) prefer three p
    let data := fun source : Solutions BinaryILP.problem p => MemoizedPrograms.run (program state.script) source.val
    have agreement : ∀ source : Solutions BinaryILP.problem p,MemoizedPrograms.assignment (data source)=(e.encode source).val := by
      intro source
      exact (MemoizedPrograms.run_correct _ _).trans (ILPBackend.regular_encode (ipBackend prefer) source).symm
    for u in List.range (2^p.n) do
      let w := bits p.n u
      let _ : Decidable (BinaryILP.accepts p w) := by unfold BinaryILP.accepts;infer_instance
      let image := MemoizedPrograms.run (program state.script) w
      forward := forward.push (Json.mkObj [("u",toJson u),("accepted",toJson (decide (BinaryILP.accepts p w))),
        ("image",toJson image.toList)])
      images := images++[code (MemoizedPrograms.assignment image)]
    let factory := ILPBackend.output (ipBackend prefer) prefer three p
    if factory.n !=f.n || factory.clauses.map (List.map ipLiteral) !=f.clauses.map (List.map ipLiteral) then
      throw (IO.userError "regular witness target differs from the actual factory")
    ipEmitPair c p prefer three f e sourceModels (fun source => values source.val) data agreement forward images

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile (args.headD "../fixtures/circuits/ilp_frontend.json")
  let parsed ← IO.ofExcept (Json.parse text)
  let entries ← IO.ofExcept (parsed.getObjVal? "cases")
  let cases : List ILPCase ← IO.ofExcept (fromJson? entries)
  for c in cases do
    for prefer in [false,true] do
      for three in [false,true] do ipEmit c prefer three
