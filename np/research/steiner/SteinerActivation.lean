import SteinerWires
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerActivation
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open WeightedSteiner (Instance Bits)
open SteinerWires
open SteinerFrontier (neighbors active_neighbors root)

def activate {p : Instance} (s : Tape p) (narrow : Bool) (u : Fin p.n) : Tape p :=
  match p.terminal u with
  | true => setWire s (.active u) (s.wire .zero).neg
  | false => match (neighbors p u).map (fun v => s.input v.2) with
    | [] => setWire s (.active u) (s.wire .zero)
    | a::rest => disjunction s narrow (.active u) (a::rest)

theorem activate_value {p : Instance} (s : Tape p) (narrow : Bool) (u : Fin p.n) (bits : Bits p)
    (zero : s.value bits .zero=false) (q : Slot p) :
    (activate s narrow u).value bits q=
      (if q=.active u then WeightedSteiner.active p bits u else s.value bits q) := by
  rw [active_neighbors]
  cases terminal : p.terminal u
  case true =>
    simp only [activate,terminal,set_value,Bool.true_or,eval_neg]
    change (if q=.active u then !(s.value bits .zero) else s.value bits q)=_
    simp [zero]
  case false =>
    simp only [activate,terminal,Bool.false_or]
    cases lit : neighbors p u with
    | nil =>
      simp only [List.map_nil,set_value,List.any_nil]
      change (if q=.active u then s.value bits .zero else s.value bits q)=_
      rw [zero]
    | cons h t =>
      simp only [List.map_cons,disjunction_value,List.any_cons,
        List.any_map,Function.comp_def,input_value]

theorem activate_valid {p : Instance} (s : Tape p) (narrow : Bool) (u : Fin p.n) (bits : Bits p) :
    valid (activate s narrow u).script bits=valid s.script bits := by
  cases terminal : p.terminal u
  · cases ns : neighbors p u
    · rw [activate,terminal,ns]
      rfl
    · rw [activate,terminal,ns]
      exact gate_valid _ _ _ _
  · rw [activate,terminal]
    rfl

def actives {p : Instance} (s : Tape p) (narrow : Bool) : List (Fin p.n) → Tape p
  | [] => s
  | u::rest => actives (activate s narrow u) narrow rest

theorem actives_valid {p : Instance} (s : Tape p) (narrow : Bool) (xs : List (Fin p.n)) (bits : Bits p) :
    valid (actives s narrow xs).script bits=valid s.script bits := by
  induction xs generalizing s with
  | nil => rfl
  | cons u rest ih => exact (ih (activate s narrow u)).trans (activate_valid s narrow u bits)

theorem actives_elsewhere {p : Instance} (s : Tape p) (narrow : Bool) (xs : List (Fin p.n)) (bits : Bits p)
    (zero : s.value bits .zero=false) (q : Slot p) (different : ∀ v∈xs,q≠.active v) :
    (actives s narrow xs).value bits q=s.value bits q := by
  induction xs generalizing s with
  | nil => rfl
  | cons u rest ih =>
    have off : (activate s narrow u).value bits .zero=false := by rw [activate_value s narrow u bits zero]; simpa using zero
    rw [actives,ih _ off (fun u hit => different u (List.mem_cons_of_mem _ hit)),
      activate_value s narrow u bits zero,ite_eq_right (different u (List.mem_cons_self ..))]

theorem actives_values {p : Instance} (s : Tape p) (narrow : Bool) (xs : List (Fin p.n)) (bits : Bits p)
    (zero : s.value bits .zero=false) (v : Fin p.n) :
    (actives s narrow xs).value bits (.active v)=
      (if v∈xs then WeightedSteiner.active p bits v else s.value bits (.active v)) := by
  induction xs generalizing s with
  | nil => simp [actives]
  | cons u rest ih =>
    have off : (activate s narrow u).value bits .zero=false := by rw [activate_value s narrow u bits zero]; simpa using zero
    rw [actives,ih _ off,activate_value s narrow u bits zero]
    by_cases hit : v∈rest <;> by_cases same : v=u <;> simp [same,hit]

def rootStep {p : Instance} (s : Tape p) (u : Fin p.n) : Tape p :=
  let t := conjunction s (.old u) (s.wire (.active u)) (s.wire .seen).neg
  binaryOr t .seen (t.wire .seen) (t.wire (.active u))

theorem rootStep_value {p : Instance} (s : Tape p) (u : Fin p.n) (bits : Bits p) (q : Slot p) :
    (rootStep s u).value bits q=
      (if q=.seen then s.value bits .seen || s.value bits (.active u) else
        if q=.old u then s.value bits (.active u) && !(s.value bits .seen) else s.value bits q) := by
  let t := conjunction s (.old u) (s.wire (.active u)) (s.wire .seen).neg
  change (binaryOr t .seen (t.wire .seen) (t.wire (.active u))).value bits q=_
  rw [binaryOr_value]
  change (if q=.seen then t.value bits .seen || t.value bits (.active u) else t.value bits q)=_
  have seen : t.value bits .seen=s.value bits .seen := by simp [t,conjunction_value]
  have isActive : t.value bits (.active u)=s.value bits (.active u) := by simp [t,conjunction_value]
  rw [seen,isActive]
  have value := conjunction_value s (.old u) (s.wire (.active u)) (s.wire .seen).neg bits q
  change t.value bits q=_ at value
  rw [value,eval_neg]
  rfl

def roots {p : Instance} (s : Tape p) : List (Fin p.n) → Tape p
  | [] => s
  | u::rest => roots (rootStep s u) rest

theorem roots_valid {p : Instance} (s : Tape p) (xs : List (Fin p.n)) (bits : Bits p) :
    valid (roots s xs).script bits=valid s.script bits := by
  induction xs generalizing s with
  | nil => rfl
  | cons u rest ih =>
    change valid (roots (rootStep s u) rest).script bits=_
    rw [ih]
    simp only [rootStep,conjunction,binaryOr,gate_valid]

theorem roots_elsewhere {p : Instance} (s : Tape p) (xs : List (Fin p.n)) (bits : Bits p) (q : Slot p)
    (notSeen : q≠.seen) (notRoot : ∀ u∈xs,q≠.old u) :
    (roots s xs).value bits q=s.value bits q := by
  induction xs generalizing s with
  | nil => rfl
  | cons u rest ih =>
    rw [roots,ih _ (fun v mem => notRoot v (List.mem_cons_of_mem _ mem)),rootStep_value,
      ite_eq_right notSeen,ite_eq_right (notRoot u (List.mem_cons_self ..))]

theorem roots_seen {p : Instance} (s : Tape p) (xs : List (Fin p.n)) (bits : Bits p) :
    (roots s xs).value bits .seen=(s.value bits .seen || xs.any (fun v => s.value bits (.active v))) := by
  induction xs generalizing s with
  | nil => simp [roots]
  | cons u rest ih =>
    rw [roots,ih,rootStep_value]
    simp only [ite_true,List.any_cons,Bool.or_assoc]
    have invariant (v : Fin p.n) :
        (rootStep s u).value bits (.active v)=s.value bits (.active v) := by simp [rootStep_value]
    simp only [invariant]

theorem roots_least {p : Instance} (s : Tape p) (xs : List (Fin p.n)) (bits : Bits p) (v : Fin p.n)
    (unique : xs.Nodup) :
    (roots s xs).value bits (.old v)=
      (if v∈xs then (!(s.value bits .seen) && (xs.find? (fun u => s.value bits (.active u))==some v))
      else s.value bits (.old v)) := by
  induction xs generalizing s with
  | nil => simp [roots]
  | cons u rest ih =>
    have uniqueTail := (List.nodup_cons.mp unique).2
    rw [roots,ih _ uniqueTail]
    have held (i : Fin p.n) : (rootStep s u).value bits (.active i)=s.value bits (.active i) := by simp [rootStep_value]
    simp [held,rootStep_value,List.find?_cons,List.mem_cons]
    by_cases same : v=u
    · subst v
      have noTail := (List.nodup_cons.mp unique).1
      have notFound : (rest.find? (fun i => s.value bits (.active i))==some u)=false := by
        apply Bool.eq_false_iff.mpr
        intro h
        exact noTail (List.mem_of_find?_eq_some (beq_iff_eq.mp h))
      cases h : s.value bits (.active u) <;> simp [noTail,h,notFound]
    · by_cases inside : v∈rest <;> cases h : s.value bits (.active u) <;>
        simp [same,Ne.symm same,inside,h]

end NPFormal.SteinerActivation
