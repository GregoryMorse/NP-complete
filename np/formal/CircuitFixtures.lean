import Lean.Data.Json
import Lean.Elab.Deriving.FromToJson
import NPFormal.ArithmeticCircuits
import NPFormal.MemoizedPrograms
import NPFormal.Testing.WitnessFixtures
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

open Lean NPFormal GadgetSubstitution FunctionalBlocks GuardedPrograms

structure CircuitCase where
  id : String
  kind : String
  n : Nat
  left : List Int
  right : List Int
  mode : String
  op : String
  carry : Int
  bound : Nat
  extra : List (List Int)
  target_mode : String
  deriving FromJson,ToJson

structure BuiltCircuit (n : Nat) where
  dimension : Nat
  script : Script n dimension
  sums : List Int
  carry : Int
  equal : Int

def circuitLiteral (n : Nat) (i : Int) : Except String (Signed (Fin n)) :=
  if h : 0<i.natAbs ∧ i.natAbs≤n then .ok ⟨⟨i.natAbs-1,by omega⟩,decide (0<i)⟩
  else .error "literal outside the preexisting coordinate domain"

def circuitLiterals (n : Nat) (xs : List Int) : Except String (List (Signed (Fin n))) :=
  xs.mapM (circuitLiteral n)

def circuitCode {n : Nat} (l : Signed (Fin n)) : Int :=
  if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)

def buildCircuit (c : CircuitCase) : Except String (BuiltCircuit c.n) := do
  let built : BuiltCircuit c.n ← if c.kind=="identity" then
      if c.op=="zero" then pure ⟨c.n,.pure (.snoc (.nil c.n) (FunctionalBlocks.empty c.n)),[],0,0⟩
      else pure ⟨c.n,.pure (.nil c.n),[],0,0⟩
    else if c.kind=="gate" then do
      if c.op=="false" then
        pure ⟨c.n+1,.pure (.snoc (.nil c.n) (BooleanCells.falseValue c.n)),[Int.ofNat (c.n+1)],0,0⟩
      else
        let a ← circuitLiteral c.n (c.left.headD 0)
        let b ← circuitLiteral c.n (c.right.headD 0)
        let cell ← if c.op=="and" then pure (BooleanCells.conj a b)
          else if c.op=="or" then pure (BooleanCells.disj a b)
          else if c.op=="xor" then pure (BooleanCells.xor a b)
          else throw "unknown Boolean cell"
        pure ⟨c.n+1,.pure (.snoc (.nil c.n) cell),[Int.ofNat (c.n+1)],0,0⟩
    else if c.kind=="word" then do
      if c.left.length != c.right.length then throw "word widths differ"
      if c.mode=="false" then
        let left ← circuitLiterals (c.n+1) c.left
        let right ← circuitLiterals (c.n+1) c.right
        let word := WordCircuits.withFalse (left.zip right)
        pure ⟨word.dimension,.pure word.program,word.sums.map circuitCode,circuitCode word.carry,0⟩
      else if c.mode=="given" then
        let left ← circuitLiterals c.n c.left
        let right ← circuitLiterals c.n c.right
        let carry ← circuitLiteral c.n c.carry
        let word := WordCircuits.compile (left.zip right) carry
        pure ⟨word.dimension,.pure word.program,word.sums.map circuitCode,circuitCode word.carry,0⟩
      else throw "unknown carry mode"
    else if c.kind=="compare" then do
      if c.bound≥2^c.left.length then throw "bound outside word capacity"
      if c.mode=="false" then
        let word ← circuitLiterals (c.n+1) c.left
        let comparison := ConstantComparison.withFalse word c.bound
        pure ⟨comparison.dimension,comparison.script,[],0,circuitCode comparison.equal⟩
      else if c.mode=="given" then
        let word ← circuitLiterals c.n c.left
        let equal ← circuitLiteral c.n c.carry
        let comparison := ConstantComparison.compileLSB word c.bound equal
        pure ⟨comparison.dimension,comparison.script,[],0,circuitCode comparison.equal⟩
      else throw "unknown equality mode"
    else if c.kind=="sum_le" then do
      if c.mode != "false" then throw "sum comparison needs the shared false prefix"
      if c.left.length != c.right.length then throw "word widths differ"
      if c.bound≥2^c.left.length then throw "bound outside word capacity"
      let left ← circuitLiterals (c.n+1) c.left
      let right ← circuitLiterals (c.n+1) c.right
      let word := WordCircuits.withFalse (left.zip right)
      let comparison := ArithmeticCircuits.sumAtMost (left.zip right) c.bound
      pure ⟨comparison.dimension,comparison.script,word.sums.map circuitCode,circuitCode word.carry,circuitCode comparison.equal⟩
    else throw "unknown circuit family"
  let assertions ← c.extra.mapM (circuitLiterals built.dimension)
  return ⟨built.dimension,.constrain built.script assertions,built.sums,built.carry,built.equal⟩

def circuitBits (n u : Nat) : Fin n → Bool := fun i => u.testBit i.val

def circuitValues {n : Nat} (w : Fin n → Bool) : List Bool := (List.finRange n).map w

def circuitWorld {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def circuitCNFLiteral {n : Nat} (l : Literal n) : Int :=
  if l.positive then Int.ofNat (l.index.val+1) else -Int.ofNat (l.index.val+1)

def circuitMetadata (c : CircuitCase) (built : BuiltCircuit c.n) (division : Bool) (f : CNF) : List (String × Json) :=
  [("case",toJson c),("division",toJson division),("factor",toJson (if division then 2 else 1 : Nat)),
   ("target_n",toJson f.n),("M",toJson f.clauses.length),
   ("L",toJson ((f.clauses.map List.length).sum)),
   ("K",toJson ((f.clauses.map List.length).foldl Nat.max 0)),
   ("id_bits",toJson (BinaryWidths.width f.n)),("witness_bits",toJson f.n),
   ("clauses",toJson (f.clauses.map (List.map circuitCNFLiteral))),
   ("ports",Json.mkObj [("sums",toJson built.sums),("carry",toJson built.carry),("equal",toJson built.equal)])]

def circuitTargetCodes (mode : String) (n : Nat) (images : List Nat) : Except String (List Nat) :=
  if mode=="complete" then
    if n≤12 then .ok (List.range (2^n)) else .error "complete target inventory exceeds the small bound"
  else if mode=="samples" then
    .ok (([0,2^n-1]++images.flatMap (fun u => u::(List.range n).map (fun i => u ^^^ 2^i))).eraseDups.mergeSort
      (fun a b => decide (a≤b)))
  else .error "unknown valuation inventory mode"

def emitCircuitModels {A : Type} (c : CircuitCase) (built : BuiltCircuit c.n) (division : Bool)
    (f : CNF) (e : WitnessEquiv A (Solutions satProblem f)) (sources : List A)
    (describe : A → Json) (data : A → Vector Bool f.n)
    (agreement : ∀ source, MemoizedPrograms.assignment (data source)=(e.encode source).val)
    (forward : Array Json) (images : List Nat) : IO Unit := do
  let codes ← IO.ofExcept (circuitTargetCodes c.target_mode f.n images)
  Testing.WitnessFixtures.emit (circuitMetadata c built division f) f e sources describe data agreement forward codes


def emitCircuit (c : CircuitCase) : IO Unit := do
  let built ← IO.ofExcept (buildCircuit c)
  let script := built.script
  let raw := rows script
  if c.target_mode=="cost" then
    for division in [false,true] do
      let metadata := if division then
        circuitMetadata c built true (FiniteCNF.formula (built.dimension+1) (CNFFreeBit.rows raw))
      else circuitMetadata c built false (GuardedPrograms.output script)
      IO.println (Json.mkObj (metadata++[("forward",Json.arr #[]),("sources",Json.arr #[]),("targets",Json.arr #[])])).compress
    return
  if c.n>4 then throw (IO.userError "source enumeration exceeds the small bound")
  let erased := program script
  let mut forward : Array Json := #[]
  let mut images : List Nat := []
  for u in List.range (2^c.n) do
    let w := circuitBits c.n u
    let image := MemoizedPrograms.run erased w
    forward := forward.push (Json.mkObj [("u",toJson u),
      ("accepted",toJson (evaluate .cnf raw (MemoizedPrograms.assignment image))),
      ("image",toJson image.toList)])
    images := images++[circuitWorld (MemoizedPrograms.assignment image)]
  let models := FiniteModels.filterEnumeration (CanonicalColumns.columns c.n) (MemoizedPrograms.valid script)
  emitCircuitModels c built false (GuardedPrograms.output script) (MemoizedPrograms.ordinaryWitnesses script)
    models.values (fun source => Json.mkObj [("bits",toJson (circuitValues source.val)),("tag",Json.null)])
    (fun source => MemoizedPrograms.run erased source.val) (MemoizedPrograms.encode_correct script) forward images
  emitCircuitModels c built true (FiniteCNF.formula (built.dimension+1) (CNFFreeBit.rows raw))
    (MemoizedPrograms.strictWitnesses script) (models.values.flatMap (fun source => [(source,false),(source,true)]))
    (fun source => Json.mkObj [("bits",toJson (circuitValues source.1.val)),("tag",toJson source.2)])
    (fun source => MemoizedPrograms.strictRun script source.1.val source.2)
    (fun source => MemoizedPrograms.strict_encode_correct script source.1 source.2) forward
    (images.flatMap (fun u => [u,u+2^built.dimension]))

def main (args : List String) : IO Unit := do
  let text ← IO.FS.readFile (args.headD "../fixtures/circuits/arithmetic_circuits.json")
  let parsed ← IO.ofExcept (Json.parse text)
  let array ← IO.ofExcept (parsed.getObjVal? "cases")
  let cases : List CircuitCase ← IO.ofExcept (fromJson? array)
  for c in cases do emitCircuit c
