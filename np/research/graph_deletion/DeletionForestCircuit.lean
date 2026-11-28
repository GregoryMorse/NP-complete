import DeletionForestValidity
import DeletionSymmetricClosure
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionForestCircuit
open TightCoverBudget DeletionLogic DeletionWarshall DeletionWarshallCircuit GadgetSubstitution
open DeletionForestMerge (update)
open DeletionForestValidity (Active scan initial)
open DeletionSymmetricClosure (Symmetric reflect upperCells reflect_truth fill_reflect)

def crossing {n : Nat} (s : State n) (r : Wires s n) (e : Fin n × Fin n) (a b : Fin n) :
    Result s (fun w => (read s r w a e.1 && read s r w e.2 b) ||
      (read s r w a e.2 && read s r w e.1 b)) := by
  let first := calculate s .conj (r a e.1) (r e.2 b)
  let second := calculate first.state .conj (first.kept.wire (r a e.2)) (first.kept.wire (r e.1 b))
  let either := calculate second.state .disj (second.kept.wire first.bit) second.bit
  refine ⟨either.state,(first.kept.trans second.kept).trans either.kept,either.bit,
    (either.guard_eq.trans second.guard_eq).trans first.guard_eq,?_⟩
  intro w
  rw [either.bit_correct,second.kept.eval,first.bit_correct,second.bit_correct,first.kept.eval,first.kept.eval]
  rfl

def updateCell {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N)
    (e : Fin n × Fin n) (a b : Fin n) :
    Result s (fun w => update (read s r w) (active.eval (s.values w)) e.1 e.2 a b) := by
  let paths := crossing s r e a b
  let new := calculate paths.state .conj (paths.kept.wire active) paths.bit
  let keep := paths.kept.trans new.kept
  let both := calculate new.state .disj (keep.wire (r a b)) new.bit
  refine ⟨both.state,keep.trans both.kept,both.bit,(both.guard_eq.trans new.guard_eq).trans paths.guard_eq,?_⟩
  intro w
  rw [both.bit_correct,keep.eval,new.bit_correct,paths.kept.eval,paths.bit_correct]
  rfl

def fillUpdate {n : Nat} (s : State n) (r out : Wires s n) (active : Wire s.N)
    (e : Fin n × Fin n) (cs : List (Fin n × Fin n)) :
    Compiled s n (fun w => fill (update (read s r w) (active.eval (s.values w)) e.1 e.2)
      (read s out w) cs) :=
  match cs with
  | [] => ⟨s,Keeps.same s,out,rfl,fun _ => rfl⟩
  | ij::rest => by
    let next := updateCell s r active e ij.1 ij.2
    let writes := put (carry next.kept out) ij next.bit
    let tail := fillUpdate next.state (carry next.kept r) writes (next.kept.wire active) e rest
    refine ⟨tail.state,next.kept.trans tail.keeps,tail.matrix,tail.guard_eq.trans next.guard_eq,?_⟩
    intro w
    rw [tail.values]
    change fill (update (read next.state (carry next.kept r) w)
      ((next.kept.wire active).eval (next.state.values w)) e.1 e.2) (read next.state writes w) rest=_
    rw [next.kept.eval,carry_read,show writes=put (carry next.kept out) ij next.bit from rfl,
      read_put,carry_read,next.bit_correct]
    rfl

theorem update_symmetric {n : Nat} (r : Matrix n Bool) (h : Symmetric r) (active : Bool) (u v : Fin n) :
    Symmetric (update r active u v) := by
  constructor
  · intro a b
    unfold update
    rw [h.flip a b,h.flip a u,h.flip v b,h.flip a v,h.flip u b,
      Bool.and_comm (r u a) (r b v),Bool.and_comm (r v a) (r b u),
      Bool.or_comm (r b v && r u a) (r b u && r v a)]
  · intro a
    simp [update,h.diagonal]

def phase {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N) (e : Fin n × Fin n)
    (symm : ∀ w,Symmetric (read s r w)) :
    Compiled s n (fun w => update (read s r w) (active.eval (s.values w)) e.1 e.2) := by
  let updated := fillUpdate s r r active e (upperCells n)
  refine ⟨updated.state,updated.keeps,reflect updated.matrix updated.state.zero.neg,updated.guard_eq,?_⟩
  intro w
  rw [reflect_truth,updated.values]
  exact fill_reflect _ _ (update_symmetric _ (symm w) _ _ _)

def guardRows {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N) (e : Fin n × Fin n) :
    Formula (Fin s.N) :=
  DeletionLogic.guardRows s.zero active (r e.1 e.2)

def block {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N) (e : Fin n × Fin n) : State n :=
  constrain s (guardRows s r active e)

theorem block_keeps {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N) (e : Fin n × Fin n) :
    Keeps s (block s r active e) :=
  ⟨Nat.le_refl _,fun _ _ => rfl⟩

theorem block_valid {n : Nat} (s : State n) (r : Wires s n) (active : Wire s.N) (e : Fin n × Fin n)
    (w : Fin n → Bool) :
    (block s r active e).valid w=(s.valid w && !(active.eval (s.values w) && read s r w e.1 e.2)) :=
  exclude_truth s active (r e.1 e.2) w

structure Step {n : Nat} (s : State n) (r : Wires s n) (e : Fin n × Fin n) where
  state : State n
  keeps : Keeps s state
  matrix : Wires state n
  values : ∀ w,read state matrix w=update (read s r w) (Active e w) e.1 e.2
  valid : ∀ w,state.valid w=(s.valid w && !(Active e w && read s r w e.1 e.2))

def use {n : Nat} (e : Fin n × Fin n) : DeletionDirectedInit.Test n := .vertices e.1 e.2

def insert {n : Nat} (s : State n) (r : Wires s n) (e : Fin n × Fin n)
    (symm : ∀ w,Symmetric (read s r w)) : Step s r e := by
  let present := DeletionDirectedInit.gate s (use e)
  let old := carry present.kept r
  let allowed := block present.state old present.bit e
  let kept := block_keeps present.state old present.bit e
  let oldAllowed := carry kept old
  have symmAllowed (w : Fin n → Bool) : Symmetric (read allowed oldAllowed w) := by
    change Symmetric (read allowed (carry kept (carry present.kept r)) w)
    rw [carry_read,carry_read]
    exact symm w
  let changed := phase allowed oldAllowed (kept.wire present.bit) e symmAllowed
  refine ⟨changed.state,(present.kept.trans kept).trans changed.keeps,changed.matrix,?_,?_⟩
  · intro w
    rw [changed.values]
    change update (read allowed (carry kept (carry present.kept r)) w)
      ((kept.wire present.bit).eval (allowed.values w)) e.1 e.2=_
    rw [carry_read,carry_read,kept.eval,present.bit_correct]
    rfl
  · intro w
    rw [changed.guard_eq]
    change (block present.state (carry present.kept r) present.bit e).valid w=_
    rw [block_valid,present.guard_eq,present.bit_correct,carry_read]
    rfl

theorem after_symmetric {n : Nat} (s : State n) (r : Wires s n) (e : Fin n × Fin n)
    (symm : ∀ w,Symmetric (read s r w)) (w : Fin n → Bool) :
    Symmetric (read (insert s r e symm).state (insert s r e symm).matrix w) := by
  rw [(insert s r e symm).values]
  exact update_symmetric _ (symm w) _ _ _

def finish {n : Nat} (s : State n) (r : Wires s n) (symm : ∀ w,Symmetric (read s r w))
    (es : Edges n) : State n :=
  match es with
  | [] => s
  | e::rest =>
    let step := insert s r e symm
    finish step.state step.matrix (after_symmetric s r e symm) rest

theorem finish_valid {n : Nat} (s : State n) (r : Wires s n) (symm : ∀ w,Symmetric (read s r w))
    (es : Edges n) (w : Fin n → Bool) : (finish s r symm es).valid w=(s.valid w && scan (read s r w) w es) := by
  induction es generalizing s with
  | nil => simp [finish,scan]
  | cons e rest ih =>
    let step := insert s r e symm
    rw [finish,ih]
    change (step.state.valid w && scan (read step.state step.matrix w) w rest)=_
    rw [step.valid,step.values,scan,Bool.and_assoc]

def empty {n : Nat} (s : State n) : Wires s n := reflect (fun _ _ => s.zero) s.zero.neg

theorem empty_values {n : Nat} (s : State n) (w : Fin n → Bool) : read s (empty s) w=initial := by
  rw [empty,reflect_truth]
  funext a b
  by_cases before : a<b
  · have ne : a≠b := Fin.ne_of_lt before
    simp [reflect,before,initial,ne,DeletionWarshallCircuit.read]
  · by_cases after : b<a
    · have ne : a≠b := Ne.symm (Fin.ne_of_lt after)
      simp [reflect,before,after,initial,ne,DeletionWarshallCircuit.read]
    · have eq : a=b := Fin.ext (by
        change ¬a.val<b.val at before
        change ¬b.val<a.val at after
        omega)
      simp [reflect,before,after,initial,eq]

theorem empty_symmetric {n : Nat} (s : State n) (w : Fin n → Bool) : Symmetric (read s (empty s) w) := by
  rw [empty_values]
  exact ⟨fun a b => by simp [initial,eq_comm],fun a => by simp [initial]⟩

def reach {n : Nat} (s : State n) (es : Edges n) : State n :=
  finish s (empty s) (empty_symmetric s) es

theorem reach_valid {n : Nat} (s : State n) (es : Edges n) (ordered : DeletionForestValidity.Ordered es)
    (w : Fin n → Bool) :
    (reach s es).valid w=true ↔ s.valid w=true ∧ DeletionForestValidity.Forest (DeletionForestValidity.Live es w) := by
  rw [reach,finish_valid,empty_values,Bool.and_eq_true,DeletionForestValidity.valid_initial es w ordered]

end NPFormal.DeletionForestCircuit
