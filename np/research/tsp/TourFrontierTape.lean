import TourEdgeWitnesses
import CircuitGateBlocks
import NPFormal.GuardedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourFrontierTape
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open TourEdgeWitnesses (Bits adj edgeIndex)
open PermutationMatrix (pairs)

structure Tape (n : Nat) where
  dim : Nat
  script : Script (pairs n).length dim
  zero : Signed (Fin dim)
  old : Fin n → Signed (Fin dim)
  next : Fin n → Signed (Fin dim)
  incoming : List (Signed (Fin dim))

def Tape.world {n : Nat} (s : Tape n) (bits : Bits n) : Fin s.dim → Bool :=
  Program.eval (program s.script) bits

def Tape.nextValue {n : Nat} (s : Tape n) (bits : Bits n) (v : Fin n) : Bool :=
  (s.next v).eval (s.world bits)

def Tape.oldValue {n : Nat} (s : Tape n) (bits : Bits n) (v : Fin n) : Bool :=
  (s.old v).eval (s.world bits)

def Tape.zeroValue {n : Nat} (s : Tape n) (bits : Bits n) : Bool :=
  s.zero.eval (s.world bits)

def Tape.values {n : Nat} (s : Tape n) (bits : Bits n) : List Bool :=
  s.incoming.map (fun x => x.eval (s.world bits))

def initialized {n N : Nat} (s : Script (pairs n).length N) (zero : Signed (Fin N)) (root : Fin n) : Tape n :=
  let init := fun v => if v=root then zero.neg else zero
  ⟨N,s,zero,init,init,[]⟩

def enter {n : Nat} (s : Tape n) (root : Fin n) : Tape n :=
  {s with next := fun v => if v=root then s.zero.neg else s.zero, incoming := []}

def roundDone {n : Nat} (s : Tape n) : Tape n := {s with old := s.next}

def add {n : Nat} (s : Tape n) (u v : Fin n) : Tape n :=
  let edge := if diff : u≠v then liftLiteral s.script ⟨edgeIndex u v diff,true⟩ else s.zero
  let cell := BooleanCells.conj edge (s.old v)
  ⟨s.dim+1,.block s.script cell,signedInput s.zero,fun v => signedInput (s.old v),
    fun v => signedInput (s.next v),(s.incoming.map signedInput)++[helper s.dim 1 0]⟩

theorem edge_value {n : Nat} (s : Tape n) (u v : Fin n) (bits : Bits n)
    (zero : s.zeroValue bits=false) :
    (if diff : u≠v then liftLiteral s.script ⟨edgeIndex u v diff,true⟩ else s.zero).eval (s.world bits)=adj bits u v := by
  by_cases diff : u≠v
  · simp only [dite_eq_left diff,adj,Tape.world,liftLiteral_eval]
    rfl
  · simpa only [dite_eq_right diff,adj,Tape.zeroValue] using zero

theorem add_values {n : Nat} (s : Tape n) (u v : Fin n) (bits : Bits n) (zero : s.zeroValue bits=false) :
    let r := add s u v
    valid r.script bits=valid s.script bits ∧ r.zeroValue bits=s.zeroValue bits ∧
      r.oldValue bits=s.oldValue bits ∧ r.nextValue bits=s.nextValue bits ∧
      r.values bits=s.values bits++[adj bits u v && s.oldValue bits v] := by
  have h := edge_value s u v bits zero
  refine ⟨block_valid _ _ _,?_,?_,?_,?_⟩
  · simp [add,Tape.world,Tape.zeroValue,program,Program.eval]
  · funext i
    simp [add,Tape.world,Tape.oldValue,program,Program.eval]
  · funext i
    simp [add,Tape.world,Tape.nextValue,program,Program.eval]
  · simp [add,Tape.world,Tape.values,Tape.oldValue,program,Program.eval,BooleanCells.conj,BooleanCells.values,
      List.map_append,List.map_map,Function.comp_def]
    exact congrArg (fun b => b && s.oldValue bits v) (by simpa [Tape.world] using h)

def emit {n : Nat} (s : Tape n) (narrow : Bool) (u : Fin n) : Tape n :=
  let f := CircuitGateBlocks.orGate narrow (s.old u::s.incoming)
  let lift := Program.liftLiteral f.program
  ⟨_,appendProgram s.script f.program,lift s.zero,fun v => lift (s.old v),
    fun v => if v=u then f.output else lift (s.next v),[]⟩

theorem emit_values {n : Nat} (s : Tape n) (narrow : Bool) (u : Fin n) (bits : Bits n) :
    let r := emit s narrow u
    valid r.script bits=valid s.script bits ∧ r.zeroValue bits=s.zeroValue bits ∧
      r.oldValue bits=s.oldValue bits ∧
      ∀ v, r.nextValue bits v=(if v=u then s.oldValue bits u || (s.values bits).any id else s.nextValue bits v) := by
  let f := CircuitGateBlocks.orGate narrow (s.old u::s.incoming)
  have eval := CircuitGateBlocks.or_value narrow (s.old u::s.incoming) (s.world bits)
  refine ⟨appendProgram_valid _ _ _,?_,?_,?_⟩
  · simp [emit,Tape.zeroValue,Tape.world,appendProgram_program,Program.concat_eval]
  · funext v
    simp [emit,Tape.oldValue,Tape.world,appendProgram_program,Program.concat_eval]
  · intro v
    by_cases same : v=u
    · subst v
      simp only [emit,Tape.nextValue,Tape.world,appendProgram_program,Program.concat_eval,ite_true]
      change f.output.eval (f.program.eval (s.world bits))=_
      simpa only [Tape.oldValue,Tape.values,List.any_cons,List.any_map,Function.comp_def,id_eq] using eval
    · simp [emit,Tape.nextValue,Tape.world,appendProgram_program,Program.concat_eval,same]

end NPFormal.TourFrontierTape
