import SteinerFrontier
import CircuitGateBlocks
import NPFormal.GuardedPrograms
import NPFormal.WeightedWords
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerWires
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open WeightedSteiner (Instance Bits)

inductive Slot (p : Instance) where
  | zero
  | seen
  | active (u : Fin p.n)
  | old (u : Fin p.n)
  | next (u : Fin p.n)
  | incoming (i : Fin p.edges.length)
  deriving DecidableEq

structure Tape (p : Instance) where
  dim : Nat
  script : Script p.edges.length dim
  wire : Slot p → Signed (Fin dim)

def Tape.world {p : Instance} (s : Tape p) (bits : Bits p) : Fin s.dim → Bool :=
  Program.eval (program s.script) bits

def Tape.value {p : Instance} (s : Tape p) (bits : Bits p) (key : Slot p) : Bool :=
  (s.wire key).eval (s.world bits)

def Tape.input {p : Instance} (s : Tape p) (i : Fin p.edges.length) : Signed (Fin s.dim) :=
  liftLiteral s.script ⟨i,true⟩

@[simp] theorem input_value {p : Instance} (s : Tape p) (bits : Bits p) (i : Fin p.edges.length) :
    (s.input i).eval (s.world bits)=bits i :=
  liftLiteral_eval s.script ⟨i,true⟩ bits

def seed (p : Instance) : Tape p :=
  ⟨p.edges.length+1,.pure (WordCircuits.falsePrefix _),fun _ => helper _ 1 0⟩

theorem seed_value (p : Instance) (bits : Bits p) (key : Slot p) : (seed p).value bits key=false :=
  WeightedWords.falseInput_zero bits

def setWire {p : Instance} (s : Tape p) (key : Slot p) (l : Signed (Fin s.dim)) : Tape p :=
  {s with wire := fun q => if q=key then l else s.wire q}

theorem set_value {p : Instance} (s : Tape p) (key : Slot p) (l : Signed (Fin s.dim)) (bits : Bits p) (q : Slot p) :
    (setWire s key l).value bits q=(if q=key then l.eval (s.world bits) else s.value bits q) := by
  by_cases same : q=key <;> simp [same,Tape.value,Tape.world,setWire]

def runGate {p : Instance} (s : Tape p) {narrow : Bool} (key : Slot p)
    (f : CircuitGateBlocks.Fragment s.dim narrow) : Tape p :=
  let t : Tape p := ⟨_,appendProgram s.script f.program,fun q => Program.liftLiteral f.program (s.wire q)⟩
  setWire t key f.output

theorem gate_valid {p : Instance} (s : Tape p) {narrow : Bool} (key : Slot p)
    (f : CircuitGateBlocks.Fragment s.dim narrow) (bits : Bits p) :
    valid (runGate s key f).script bits=valid s.script bits :=
  appendProgram_valid _ _ _

theorem gate_value {p : Instance} (s : Tape p) {narrow : Bool} (key : Slot p)
    (f : CircuitGateBlocks.Fragment s.dim narrow) (bits : Bits p) (q : Slot p) :
    (runGate s key f).value bits q=
      (if q=key then f.output.eval (f.program.eval (s.world bits)) else s.value bits q) := by
  unfold runGate
  rw [set_value]
  by_cases same : q=key <;> simp [same,Tape.world,Tape.value,appendProgram_program,Program.concat_eval]

def disjunction {p : Instance} (s : Tape p) (narrow : Bool) (key : Slot p)
    (args : List (Signed (Fin s.dim))) : Tape p :=
  runGate s key (CircuitGateBlocks.orGate narrow args)

theorem disjunction_value {p : Instance} (s : Tape p) (narrow : Bool) (key : Slot p)
    (args : List (Signed (Fin s.dim))) (bits : Bits p) (q : Slot p) :
    (disjunction s narrow key args).value bits q=
      (if q=key then args.any (fun l => l.eval (s.world bits)) else s.value bits q) := by
  unfold disjunction
  rw [gate_value,CircuitGateBlocks.or_value]

def conjunction {p : Instance} (s : Tape p) (key : Slot p) (a b : Signed (Fin s.dim)) : Tape p :=
  runGate s key (CircuitGateBlocks.andChain true a [b])

theorem conjunction_value {p : Instance} (s : Tape p) (key : Slot p) (a b : Signed (Fin s.dim))
    (bits : Bits p) (q : Slot p) :
    (conjunction s key a b).value bits q=
      (if q=key then a.eval (s.world bits) && b.eval (s.world bits) else s.value bits q) := by
  unfold conjunction
  rw [gate_value,CircuitGateBlocks.and_value]
  simp

def binaryOr {p : Instance} (s : Tape p) (key : Slot p) (a b : Signed (Fin s.dim)) : Tape p :=
  runGate s key (narrow:=true)
    ⟨s.dim+1,.snoc (.nil _) (BooleanCells.disj a b),helper s.dim 1 0,fun _ => ⟨trivial,(BooleanCells.width a b).2.1⟩⟩

theorem binaryOr_value {p : Instance} (s : Tape p) (key : Slot p) (a b : Signed (Fin s.dim))
    (bits : Bits p) (q : Slot p) :
    (binaryOr s key a b).value bits q=
      (if q=key then a.eval (s.world bits) || b.eval (s.world bits) else s.value bits q) := by
  rw [binaryOr,gate_value]
  simp [Program.eval,BooleanCells.disj,BooleanCells.values]

theorem gate_bounded {p : Instance} (s : Tape p) (q : Slot p)
    (f : CircuitGateBlocks.Fragment s.dim true) (h : Bounded s.script 3) : Bounded (runGate s q f).script 3 :=
  appendProgram_bounded s.script f.program 3 h (f.bounded rfl)

end NPFormal.SteinerWires
