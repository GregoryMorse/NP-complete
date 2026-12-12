import SteinerActivation
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerReachTape
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open WeightedSteiner (Instance Bits)
open SteinerWires
open SteinerFrontier (neighbors mem_neighbors step rounds)

abbrev Arc (p : Instance) := Fin p.n × Fin p.edges.length

def productWire {p : Instance} (s : Tape p) (e : Arc p) : Tape p :=
  conjunction s (.incoming e.2) (s.input e.2) (s.wire (.old e.1))

theorem product_value {p : Instance} (s : Tape p) (e : Arc p) (bits : Bits p) (q : Slot p) :
    (productWire s e).value bits q=
      (if q=.incoming e.2 then bits e.2 && s.value bits (.old e.1) else s.value bits q) := by
  rw [productWire,conjunction_value,input_value]
  rfl

def products {p : Instance} (s : Tape p) : List (Arc p) → Tape p
  | [] => s
  | e::rest => products (productWire s e) rest

theorem products_valid {p : Instance} (s : Tape p) (es : List (Arc p)) (bits : Bits p) :
    valid (products s es).script bits=valid s.script bits := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    change valid (products (productWire s e) rest).script bits=_
    rw [ih]
    exact gate_valid _ _ _ _

theorem products_keep {p : Instance} (s : Tape p) (es : List (Arc p)) (bits : Bits p) (q : Slot p)
    (outside : ∀ e∈es,q≠.incoming e.2) : (products s es).value bits q=s.value bits q := by
  induction es generalizing s with
  | nil => rfl
  | cons e rest ih =>
    rw [products,ih _ (fun e mem => outside e (List.mem_cons_of_mem _ mem)),product_value,
      ite_eq_right (outside e (List.mem_cons_self ..))]

theorem neighbor_unique {p : Instance} (u : Fin p.n) (a b : Arc p)
    (aIn : a∈neighbors p u) (bIn : b∈neighbors p u) (same : a.2=b.2) : a=b := by
  have hit := (mem_neighbors p u a.1 a.2).mp aIn
  have hit' := (mem_neighbors p u b.1 b.2).mp bIn
  rw [same,hit'] at hit
  exact Prod.ext (Option.some.inj hit).symm same

theorem products_hit {p : Instance} (s : Tape p) (u : Fin p.n) (es : List (Arc p))
    (sub : es⊆neighbors p u) (bits : Bits p) (e : Arc p) (chosen : e∈es) :
    (products s es).value bits (.incoming e.2)= (bits e.2 && s.value bits (.old e.1)) := by
  induction es generalizing s with
  | nil => cases chosen
  | cons f rest ih =>
    change (products (productWire s f) rest).value bits (.incoming e.2)=_
    by_cases inRest : e∈rest
    · rw [ih _ (fun a mem => sub (List.mem_cons_of_mem _ mem)) inRest,product_value]
      rfl
    · have eq : e=f := (List.mem_cons.mp chosen).resolve_right inRest
      rw [products_keep,product_value,eq,ite_eq_left (rfl : Slot.incoming (p:=p) f.2=Slot.incoming f.2)]
      intro a mem same
      have ne : e.2=a.2 := Slot.incoming.inj same
      have eq := neighbor_unique u e a (sub chosen) (sub (List.mem_cons_of_mem _ mem)) ne
      exact inRest (eq.symm ▸ mem)

def row {p : Instance} (s : Tape p) (narrow : Bool) (u : Fin p.n) : Tape p :=
  let t := products s (neighbors p u)
  disjunction t narrow (.next u) (t.wire (.old u)::(neighbors p u).map (fun e => t.wire (.incoming e.2)))

theorem row_valid {p : Instance} (s : Tape p) (narrow : Bool) (u : Fin p.n) (bits : Bits p) :
    valid (row s narrow u).script bits=valid s.script bits :=
  (gate_valid _ _ _ _).trans (products_valid s (neighbors p u) bits)

theorem row_keep {p : Instance} (s : Tape p) (narrow : Bool) (u : Fin p.n) (bits : Bits p) (q : Slot p)
    (notNext : q≠.next u) (notIncoming : ∀ i,q≠.incoming i) :
    (row s narrow u).value bits q=s.value bits q := by
  unfold row
  rw [disjunction_value,ite_eq_right notNext]
  exact products_keep s (neighbors p u) bits q (fun e _ => notIncoming e.2)

theorem row_next {p : Instance} (s : Tape p) (narrow : Bool) (u : Fin p.n) (bits : Bits p) :
    (row s narrow u).value bits (.next u)=step p bits (fun v => s.value bits (.old v)) u := by
  let t := products s (neighbors p u)
  change (disjunction t narrow (.next u) (t.wire (.old u)::(neighbors p u).map
    (fun e => t.wire (.incoming e.2)))).value bits (.next u)=_
  rw [disjunction_value,ite_eq_left (rfl : Slot.next (p:=p) u=Slot.next u)]
  simp only [step,List.any_cons,List.any_map,Function.comp_def]
  change (t.value bits (.old u) || (neighbors p u).any (fun e => t.value bits (.incoming e.2)))=_
  rw [products_keep s (neighbors p u) bits (.old u) (by simp)]
  apply congrArg (fun x => s.value bits (.old u) || x)
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  apply exists_congr
  intro e
  apply and_congr_right
  intro mem
  rw [products_hit s u _ (fun _ h => h) bits e mem]

def rows {p : Instance} (s : Tape p) (narrow : Bool) : List (Fin p.n) → Tape p
  | [] => s
  | u::rest => rows (row s narrow u) narrow rest

theorem rows_valid {p : Instance} (s : Tape p) (narrow : Bool) (xs : List (Fin p.n)) (bits : Bits p) :
    valid (rows s narrow xs).script bits=valid s.script bits := by
  induction xs generalizing s with
  | nil => rfl
  | cons u rest ih => exact (ih (row s narrow u)).trans (row_valid s narrow u bits)

theorem rows_keep {p : Instance} (s : Tape p) (narrow : Bool) (xs : List (Fin p.n)) (bits : Bits p) (q : Slot p)
    (notNext : ∀ u∈xs,q≠.next u) (notIncoming : ∀ i,q≠.incoming i) :
    (rows s narrow xs).value bits q=s.value bits q := by
  induction xs generalizing s with
  | nil => rfl
  | cons u rest ih =>
    rw [rows,ih _ (fun u hit => notNext u (List.mem_cons_of_mem _ hit)),
      row_keep s narrow u bits q (notNext u (List.mem_cons_self ..)) notIncoming]

theorem rows_next {p : Instance} (s : Tape p) (narrow : Bool) (xs : List (Fin p.n)) (bits : Bits p)
    (u : Fin p.n) (hit : u∈xs) :
    (rows s narrow xs).value bits (.next u)=step p bits (fun v => s.value bits (.old v)) u := by
  induction xs generalizing s with
  | nil => cases hit
  | cons v rest ih =>
    by_cases inside : u∈rest
    · rw [rows,ih _ inside]
      have before (w : Fin p.n) : (row s narrow v).value bits (.old w)=s.value bits (.old w) :=
        row_keep s narrow v bits _ (by simp) (by simp)
      simp only [before]
    · have eq := (List.mem_cons.mp hit).resolve_right inside
      subst v
      rw [rows,rows_keep _ _ _ _ (.next u) (fun v mem eq => inside ((Slot.next.inj eq).symm ▸ mem)) (by simp),
        row_next]

def round {p : Instance} (s : Tape p) (narrow : Bool) : Tape p :=
  let t := rows s narrow (List.finRange p.n)
  {t with wire := fun q => match q with
    | .old u => t.wire (.next u)
    | _ => t.wire q}

def run {p : Instance} (s : Tape p) (narrow : Bool) : Nat → Tape p
  | 0 => s
  | k+1 => round (run s narrow k) narrow

theorem run_valid {p : Instance} (s : Tape p) (narrow : Bool) (k : Nat) (bits : Bits p) :
    valid (run s narrow k).script bits=valid s.script bits := by
  induction k with
  | zero => rfl
  | succ k ih => exact (rows_valid (run s narrow k) narrow _ bits).trans ih

theorem run_old {p : Instance} (s : Tape p) (narrow : Bool) (k : Nat) (bits : Bits p)
    (starts : (fun v => s.value bits (.old v))=rounds p bits 0) :
    (fun v => (run s narrow k).value bits (.old v))=rounds p bits k := by
  induction k with
  | zero => exact starts
  | succ k ih =>
    funext u
    change (rows (run s narrow k) narrow (List.finRange p.n)).value bits (.next u)=_
    rw [rows_next _ _ _ _ u (List.mem_finRange u),ih]
    rfl

theorem run_keep {p : Instance} (s : Tape p) (narrow : Bool) (k : Nat) (bits : Bits p) (q : Slot p)
    (notOld : ∀ u,q≠.old u) (notNext : ∀ u,q≠.next u) (notIncoming : ∀ i,q≠.incoming i) :
    (run s narrow k).value bits q=s.value bits q := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have same : (round (run s narrow k) narrow).value bits q=
        (rows (run s narrow k) narrow (List.finRange p.n)).value bits q := by
      cases q <;> first | rfl | exact False.elim (notOld _ rfl)
    rw [run,same,rows_keep _ _ _ _ _ (fun u _ => notNext u) notIncoming,ih]

end NPFormal.SteinerReachTape
