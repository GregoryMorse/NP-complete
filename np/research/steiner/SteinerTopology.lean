import SteinerReachTape
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerTopology
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open WeightedSteiner (Instance Bits)
open SteinerWires SteinerActivation

def chooseRoots (p : Instance) (narrow : Bool) : Tape p :=
  roots (actives (seed p) narrow (List.finRange p.n)) (List.finRange p.n)

theorem root_values (p : Instance) (narrow : Bool) (bits : Bits p) :
    let s := chooseRoots p narrow
    s.value bits .zero=false ∧
      s.value bits .seen=WeightedSteiner.someActive p bits ∧
      (∀ u,s.value bits (.active u)=WeightedSteiner.active p bits u) ∧
      (fun u => s.value bits (.old u))=SteinerFrontier.rounds p bits 0 := by
  let a := actives (seed p) narrow (List.finRange p.n)
  let s := roots a (List.finRange p.n)
  have zero := seed_value p bits .zero
  have held (q : Slot p) (h : ∀ u,q≠.active u) :
      a.value bits q=false :=
    (actives_elsewhere (seed p) narrow (List.finRange p.n) bits zero q (fun u _ => h u)).trans
      (seed_value p bits q)
  have active (u : Fin p.n) : a.value bits (.active u)=WeightedSteiner.active p bits u := by
    rw [actives_values (seed p) narrow (List.finRange p.n) bits zero u,ite_eq_left (List.mem_finRange u)]
  refine ⟨?_,?_,?_,?_⟩
  · change s.value bits .zero=false
    rw [roots_elsewhere _ _ _ _ (by simp) (by simp)]
    exact held .zero (by simp)
  · change s.value bits .seen=_
    rw [roots_seen,held .seen (by simp)]
    simp only [Bool.false_or,active,WeightedSteiner.someActive]
  · intro u
    change s.value bits (.active u)=_
    rw [roots_elsewhere _ _ _ _ (by simp) (by simp),active]
  · funext u
    change s.value bits (.old u)=_
    rw [roots_least _ _ _ _ (List.nodup_finRange _),ite_eq_left (List.mem_finRange u),held .seen (by simp)]
    simp [active,SteinerFrontier.rounds,SteinerFrontier.root]

def guardRows {p : Instance} (s : Tape p) : Formula (Fin s.dim) :=
  (List.finRange p.n).map fun u => [(s.wire (.active u)).neg,s.wire (.old u)]

def compile (p : Instance) (narrow : Bool) : Tape p :=
  let s := SteinerReachTape.run (chooseRoots p narrow) narrow (p.n-1)
  {s with script := .constrain s.script (guardRows s)}

theorem guard_valid {p : Instance} (s : Tape p) (bits : Bits p) :
    valid (.constrain s.script (guardRows s)) bits=true ↔
      valid s.script bits=true ∧ ∀ u,s.value bits (.active u)=true → s.value bits (.old u)=true := by
  rw [constrain_valid,Bool.and_eq_true]
  apply and_congr_right
  intro _
  simp only [guardRows,evaluate,List.all_map,Function.comp_def,List.all_eq_true,List.mem_finRange,true_implies,
    rowTruth,List.map_cons,List.map_nil,List.any_cons,List.any_nil,Bool.or_false,id_eq,eval_neg, Tape.value,Tape.world]
  apply forall_congr'
  intro u
  cases h : (s.wire (.active u)).eval (Program.eval (program s.script) bits) <;> simp

theorem semantics (p : Instance) (narrow : Bool) (bits : Bits p) :
    let r := compile p narrow
    r.value bits .zero=false ∧ r.value bits .seen=WeightedSteiner.someActive p bits ∧
      (∀ u,r.value bits (.active u)=WeightedSteiner.active p bits u) ∧
      (valid r.script bits=true ↔ WeightedSteiner.connected p bits) := by
  let start := chooseRoots p narrow
  let r := SteinerReachTape.run start narrow (p.n-1)
  have base := root_values p narrow bits
  have rootGuard := roots_valid (actives (seed p) narrow (List.finRange p.n)) (List.finRange p.n) bits
  have always : valid r.script bits=true :=
    (SteinerReachTape.run_valid start narrow (p.n-1) bits).trans
      (rootGuard.trans ((actives_valid (seed p) narrow (List.finRange p.n) bits).trans rfl))
  have keeps (q : Slot p) (noOld : ∀ v,q≠.old v) (noNext : ∀ v,q≠.next v) (noEdge : ∀ e,q≠.incoming e) :
      (compile p narrow).value bits q=start.value bits q :=
    SteinerReachTape.run_keep start narrow (p.n-1) bits q noOld noNext noEdge
  have active (v : Fin p.n) : r.value bits (.active v)=WeightedSteiner.active p bits v :=
    (keeps (.active v) (by simp) (by simp) (by simp)).trans (base.2.2.1 v)
  refine ⟨(keeps .zero (by simp) (by simp) (by simp)).trans base.1,
    (keeps .seen (by simp) (by simp) (by simp)).trans base.2.1,active,?_⟩
  change valid (.constrain r.script (guardRows r)) bits=true ↔ _
  rw [guard_valid,always]
  simp only [eq_self,true_and]
  have reached := SteinerReachTape.run_old start narrow (p.n-1) bits base.2.2.2
  have reachedAt (v : Fin p.n) : r.value bits (.old v)=SteinerFrontier.rounds p bits (p.n-1) v :=
    congrFun reached v
  simp only [active,reachedAt]
  exact SteinerFrontier.reaches_active p bits

end NPFormal.SteinerTopology
