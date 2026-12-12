import CircuitGateBlocks
import CircuitReachability
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CircuitGateCompiler
open BooleanCircuitModel CircuitReachability CircuitGateBlocks
open FunctionalBlocks GadgetSubstitution

def operands {n : Nat} (args : List Nat) (arg : ∀ i∈args,Signed (Fin n)) :
    List (Signed (Fin n)) := args.attach.map fun i => arg i.val i.property

theorem operands_eval {n : Nat} (args : List Nat) (arg : ∀ i∈args,Signed (Fin n))
    (x : Fin n → Bool) (ref : Nat → Bool) (fixed : ∀ i (h : i∈args),(arg i h).eval x=ref i) :
    (operands args arg).map (fun l => l.eval x) = args.map ref := by
  rw [operands,List.map_map]
  calc
    _ = args.attach.map (fun i => ref i.val) := List.map_congr_left (fun i _ => fixed i.val i.property)
    _ = args.map ref := by
      rw [List.map_subtype,List.unattach_attach]
      intros
      rfl

theorem operands_any {n : Nat} (args : List Nat) (arg : ∀ i∈args,Signed (Fin n))
    (x : Fin n → Bool) (ref : Nat → Bool) (fixed : ∀ i (h : i∈args),(arg i h).eval x=ref i) :
    (operands args arg).any (fun l => l.eval x) = args.any ref := by
  simpa only [List.any_map,Function.comp_def,id_eq] using
    congrArg (fun ls : List Bool => ls.any id) (operands_eval args arg x ref fixed)

theorem operands_all {n : Nat} (args : List Nat) (arg : ∀ i∈args,Signed (Fin n))
    (x : Fin n → Bool) (ref : Nat → Bool) (fixed : ∀ i (h : i∈args),(arg i h).eval x=ref i) :
    (operands args arg).all (fun l => l.eval x) = args.all ref := by
  simpa only [List.all_map,Function.comp_def,id_eq] using
    congrArg (fun ls : List Bool => ls.all id) (operands_eval args arg x ref fixed)

def gate {n : Nat} (narrow : Bool) (g : Gate) (arg : ∀ i∈g.arguments,Signed (Fin n))
    (constant : needsConstant g=true → Signed (Fin n)) : Fragment n narrow :=
  match g with
  | .constant b => alias (if b then (constant rfl).neg else constant rfl)
  | .neg a => alias (arg a (by simp [Gate.arguments])).neg
  | .parity a b => xorGate (arg a (by simp [Gate.arguments])) (arg b (by simp [Gate.arguments]))
  | .conj [] => alias (constant rfl).neg
  | .disj [] => alias (constant rfl)
  | .conj [a] | .disj [a] => alias (arg a (by simp [Gate.arguments]))
  | .conj (a::b::args) => andChain narrow (arg a (by simp [Gate.arguments]))
    (operands (b::args) (fun i h => arg i (List.mem_cons_of_mem _ h)))
  | .disj (a::b::args) => CircuitGateBlocks.orGate narrow (operands (a::b::args) arg)

theorem gate_value {n : Nat} (narrow : Bool) (g : Gate) (arg : ∀ i∈g.arguments,Signed (Fin n))
    (constant : needsConstant g=true → Signed (Fin n))
    (x : Fin n → Bool) (ref : Nat → Bool) (fixed : ∀ i (h : i∈g.arguments),(arg i h).eval x=ref i)
    (false_value : ∀ h,(constant h).eval x=false) :
    let f := gate narrow g arg constant
    f.output.eval (f.program.eval x)=g.value ref := by
  cases g with
  | constant bit =>
    cases bit <;> simp [gate,alias,Program.eval,Gate.value] <;> exact false_value _
  | neg a =>
    simp [gate,alias,Program.eval,Gate.value]
    exact fixed _ _
  | parity a b =>
    change (xorGate (narrow:=narrow) _ _).output.eval ((xorGate _ _).program.eval x) = _
    rw [xor_value]
    simp only [Gate.value]
    erw [fixed a _,fixed b _]
  | conj args =>
    cases args with
    | nil =>
      simp [gate,alias,Program.eval,Gate.value]
      exact false_value _
    | cons a rest =>
      cases rest with
      | nil =>
        simp [gate,alias,Program.eval,Gate.value]
        exact fixed _ _
      | cons b tail =>
        simp only [gate]
        erw [and_value]
        erw [operands_all (b::tail) _ x ref (fun i h => fixed i (List.mem_cons_of_mem _ h)),fixed a _]
        rfl
  | disj args =>
    cases args with
    | nil =>
      simp [gate,alias,Program.eval,Gate.value]
      exact false_value _
    | cons a rest =>
      cases rest with
      | nil =>
        simp [gate,alias,Program.eval,Gate.value]
        exact fixed _ _
      | cons b tail =>
        simp only [gate]
        erw [or_value]
        exact operands_any _ arg x ref fixed

end NPFormal.CircuitGateCompiler
