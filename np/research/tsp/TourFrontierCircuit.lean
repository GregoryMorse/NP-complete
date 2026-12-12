import TourFrontierTape
import BoundedFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TourFrontierCircuit
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open TourFrontierTape
open TourEdgeWitnesses (Bits adj)
open PermutationMatrix (pairs)

def except {n : Nat} (u : Fin n) : List (Fin n) := (List.finRange n).filter (fun v => u != v)

theorem mem_except {n : Nat} (u v : Fin n) : v∈except u ↔ u≠v := by simp [except]

def collect {n : Nat} (s : Tape n) (u : Fin n) : List (Fin n) → Tape n
  | [] => s
  | v::rest => collect (add s u v) u rest

theorem collect_values {n : Nat} (s : Tape n) (u : Fin n) (xs : List (Fin n)) (bits : Bits n)
    (zero : s.zeroValue bits=false) :
    let r := collect s u xs
    valid r.script bits=valid s.script bits ∧ r.zeroValue bits=s.zeroValue bits ∧
      r.oldValue bits=s.oldValue bits ∧ r.nextValue bits=s.nextValue bits ∧
      r.values bits=s.values bits++xs.map (fun v => adj bits u v && s.oldValue bits v) := by
  induction xs generalizing s with
  | nil => simp [collect]
  | cons v rest ih =>
    obtain ⟨guard,rail,prior,updated,values⟩ := add_values s u v bits zero
    exact (by
      obtain ⟨guard',rail',prior',updated',values'⟩ := ih (add s u v) (rail.trans zero)
      refine ⟨guard'.trans guard,rail'.trans rail,prior'.trans prior,updated'.trans updated,?_⟩
      change (collect (add s u v) u rest).values bits=_
      rw [values',prior,values,List.append_assoc]
      rfl)

def row {n : Nat} (s : Tape n) (narrow : Bool) (u : Fin n) : Tape n :=
  emit (collect s u (except u)) narrow u

theorem row_values {n : Nat} (s : Tape n) (narrow : Bool) (root u : Fin n) (bits : Bits n)
    (zero : s.zeroValue bits=false) (fresh : s.incoming=[]) (nonroot : u≠root) :
    let r := row s narrow u
    valid r.script bits=valid s.script bits ∧ r.zeroValue bits=s.zeroValue bits ∧
      r.oldValue bits=s.oldValue bits ∧ r.incoming=[] ∧
      ∀ v, r.nextValue bits v=
        (if v=u then BoundedFrontier.step (adj bits) root (s.oldValue bits) u else s.nextValue bits v) := by
  let c := collect s u (except u)
  have cc := collect_values s u (except u) bits zero
  have ff := emit_values c narrow u bits
  refine ⟨ff.1.trans cc.1,ff.2.1.trans cc.2.1,ff.2.2.1.trans cc.2.2.1,rfl,?_⟩
  intro v
  change (emit c narrow u).nextValue bits v=_
  rw [ff.2.2.2,cc.2.2.1,cc.2.2.2.1,cc.2.2.2.2]
  have reset : s.values bits=[] := by simp [Tape.values,fresh]
  simp [reset,BoundedFrontier.step,nonroot,except,List.any_map,List.any_filter,Function.comp_def,id_eq,
    Bool.and_assoc]

def rowsFor {n : Nat} (s : Tape n) (narrow : Bool) : List (Fin n) → Tape n
  | [] => s
  | u::rest => rowsFor (row s narrow u) narrow rest

theorem rows_values {n : Nat} (s : Tape n) (narrow : Bool) (root : Fin n) (xs : List (Fin n)) (bits : Bits n)
    (zero : s.zeroValue bits=false) (fresh : s.incoming=[]) (nonroot : ∀ u∈xs,u≠root) :
    let r := rowsFor s narrow xs
    valid r.script bits=valid s.script bits ∧ r.zeroValue bits=s.zeroValue bits ∧
      r.oldValue bits=s.oldValue bits ∧ r.incoming=[] ∧
      ∀ v, r.nextValue bits v=
        (if v∈xs then BoundedFrontier.step (adj bits) root (s.oldValue bits) v else s.nextValue bits v) := by
  induction xs generalizing s with
  | nil => simp [rowsFor,fresh]
  | cons u rest ih =>
    obtain ⟨guard,rail,prior,empty,values⟩ := row_values s narrow root u bits zero fresh (nonroot u (by simp))
    have later (v : Fin n) (atV : v∈rest) : v≠root := nonroot v (List.mem_cons_of_mem u atV)
    obtain ⟨guard',rail',prior',empty',values'⟩ := ih (row s narrow u) (rail.trans zero) empty later
    refine ⟨guard'.trans guard,rail'.trans rail,prior'.trans prior,empty',?_⟩
    intro v
    change (rowsFor (row s narrow u) narrow rest).nextValue bits v=_
    rw [values',prior,values]
    by_cases same : v=u <;> by_cases inside : v∈rest <;> simp [same,inside]

def round {n : Nat} (s : Tape n) (narrow : Bool) (root : Fin n) : Tape n :=
  roundDone (rowsFor (enter s root) narrow (except root))

theorem round_values {n : Nat} (s : Tape n) (narrow : Bool) (root : Fin n) (bits : Bits n)
    (zero : s.zeroValue bits=false) :
    let r := round s narrow root
    valid r.script bits=valid s.script bits ∧ r.zeroValue bits=s.zeroValue bits ∧
      r.oldValue bits=BoundedFrontier.step (adj bits) root (s.oldValue bits) := by
  have facts := rows_values (enter s root) narrow root (except root) bits zero rfl
    (fun u hit => Ne.symm ((mem_except root u).mp hit))
  refine ⟨facts.1,facts.2.1,?_⟩
  funext v
  change (rowsFor (enter s root) narrow (except root)).nextValue bits v=_
  rw [facts.2.2.2.2]
  by_cases same : v=root
  · subst v
    simp [mem_except,enter,Tape.nextValue,Tape.world,BoundedFrontier.step,Tape.zeroValue] at zero ⊢
    exact zero
  · have included := (mem_except root v).mpr (Ne.symm same)
    rw [ite_eq_left included]
    rfl

def run {n : Nat} (s : Tape n) (narrow : Bool) (root : Fin n) : Nat → Tape n
  | 0 => s
  | k+1 => round (run s narrow root k) narrow root

theorem run_values {n : Nat} (s : Tape n) (narrow : Bool) (root : Fin n) (bits : Bits n) (depth : Nat)
    (zero : s.zeroValue bits=false) (initial : s.oldValue bits=BoundedFrontier.rounds (adj bits) root 0) :
    let r := run s narrow root depth
    valid r.script bits=valid s.script bits ∧ r.zeroValue bits=false ∧
      r.oldValue bits=BoundedFrontier.rounds (adj bits) root depth := by
  induction depth with
  | zero => exact ⟨rfl,zero,initial⟩
  | succ k ih =>
    have changed := round_values (run s narrow root k) narrow root bits ih.2.1
    refine ⟨changed.1.trans ih.1,changed.2.1.trans ih.2.1,?_⟩
    change (round (run s narrow root k) narrow root).oldValue bits=_
    rw [changed.2.2,ih.2.2]
    rfl

theorem init_values {n N : Nat} (s : Script (pairs n).length N) (zero : Signed (Fin N)) (root : Fin n)
    (bits : Bits n) (off : zero.eval (Program.eval (program s) bits)=false) :
    (initialized s zero root).oldValue bits=BoundedFrontier.rounds (adj bits) root 0 := by
  funext v
  by_cases same : v=root <;> simp [initialized,Tape.oldValue,Tape.world,BoundedFrontier.rounds,same,off]

def checks {n : Nat} (s : Tape n) (root : Fin n) : Formula (Fin s.dim) :=
  (except root).map (fun v => [s.old v])

def force {n : Nat} (s : Tape n) (root : Fin n) : Script (pairs n).length s.dim :=
  .constrain s.script (checks s root)

theorem force_valid {n : Nat} (s : Tape n) (root : Fin n) (bits : Bits n) :
    valid (force s root) bits=true ↔ valid s.script bits=true ∧ ∀ v,v≠root → s.oldValue bits v=true := by
  simp [force,checks,evaluate,rowTruth,List.all_eq_true,List.any_map,Bool.and_eq_true,mem_except,Tape.oldValue,
    Tape.world,ne_comm]

structure Result (n : Nat) where
  dim : Nat
  script : Script (pairs n).length dim
  zero : Signed (Fin dim)

def append {n N : Nat} (s : Script (pairs n).length N) (zero : Signed (Fin N)) (root : Fin n)
    (narrow : Bool) (depth : Nat) : Result n :=
  let tape := run (initialized s zero root) narrow root depth
  ⟨tape.dim,force tape root,tape.zero⟩

theorem append_values {n N : Nat} (s : Script (pairs n).length N) (zero : Signed (Fin N)) (root : Fin n)
    (narrow : Bool) (depth : Nat) (bits : Bits n) (off : zero.eval (Program.eval (program s) bits)=false) :
    let r := append s zero root narrow depth
    r.zero.eval (Program.eval (program r.script) bits)=false ∧
      (valid r.script bits=true ↔
        valid s bits=true ∧ ∀ v,BoundedFrontier.rounds (adj bits) root depth v=true) := by
  have values := run_values (initialized s zero root) narrow root bits depth off (init_values s zero root bits off)
  refine ⟨values.2.1,?_⟩
  change valid (force _ _) bits=true ↔ _
  rw [force_valid,values.1,values.2.2]
  exact and_congr_right (fun _ => ⟨fun h v => by
    by_cases present : v=root
    · subst v
      exact BoundedFrontier.root_reached _ _ _
    · exact h v present,fun h v _ => h v⟩)

end NPFormal.TourFrontierCircuit
