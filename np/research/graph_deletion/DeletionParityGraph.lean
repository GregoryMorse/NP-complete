import DeletionParityWalk
import DeletionSymmetricClosure
import DeletionCliqueBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionParityGraph
open TightCoverBudget DeletionParityWalk DeletionLogic DeletionWarshall DeletionWarshallCircuit
open DeletionCliqueBudget (adjacent)
open DeletionBidirectedView (Walk)

def Live {n : Nat} (es : Edges n) (w : Fin n → Bool) (i j : Fin n) : Prop :=
  adjacent es i j ∧ w i=false ∧ w j=false

theorem live_symm {n : Nat} (es : Edges n) (w : Fin n → Bool) (i j : Fin n) :
    Live es w i j → Live es w j i :=
  fun ⟨edge,a,b⟩ => ⟨Or.symm edge,b,a⟩

theorem live_color {n : Nat} (es : Edges n) (w : Fin n → Bool) :
    DeletionFan.Bipartite (Live es w) (fun _ => false) ↔ DeletionFan.Bipartite (adjacent es) w := by
  constructor
  · rintro ⟨color,good⟩
    exact ⟨color,fun i j a b edge => good i j rfl rfl ⟨edge,a,b⟩⟩
  · rintro ⟨color,good⟩
    exact ⟨color,fun i j _ _ ⟨edge,a,b⟩ => good i j a b edge⟩

def Hit {n : Nat} (e : Fin n × Fin n) (a b : Fin (2*n)) : Prop :=
  ((vertex a,vertex b)=e ∨ (vertex b,vertex a)=e) ∧ parity a≠parity b

instance {n : Nat} (e : Fin n × Fin n) (a b : Fin (2*n)) : Decidable (Hit e a b) := by
  unfold Hit
  infer_instance

def write {A : Type} {n : Nat} (previous : Matrix (2*n) A) (e : Fin n × Fin n) (value : A) :
    Matrix (2*n) A :=
  fun a b => if Hit e a b then value else previous a b

theorem read_write {n : Nat} (s : State n) (previous : Wires s (2*n)) (e : Fin n × Fin n) (bit : Wire s.N)
    (w : Fin n → Bool) :
    read s (write previous e bit) w=write (read s previous w) e (bit.eval (s.values w)) := by
  funext i j
  by_cases h : Hit e i j <;> simp [DeletionWarshallCircuit.read,write,h]

def use {n : Nat} (e : Fin n × Fin n) : DeletionDirectedInit.Test n := .vertices e.1 e.2

def mark {n : Nat} (w : Fin n → Bool) (old : Matrix (2*n) Bool) : Edges n → Matrix (2*n) Bool
  | [] => old
  | e::rest => mark w (write old e ((use e).eval w)) rest

theorem live_hit {n : Nat} (e : Fin n × Fin n) (a b : Fin (2*n))
    (h : Hit e a b) (w : Fin n → Bool) : (use e).eval w=(!(w (vertex a)) && !(w (vertex b))) := by
  rcases h.1 with eq | eq
  · rw [←eq]
    rfl
  · rw [←eq]
    exact Bool.and_comm _ _

def Touches {n : Nat} (es : Edges n) (a b : Fin (2*n)) : Prop := ∃ e∈es,Hit e a b

instance {n : Nat} (es : Edges n) (a b : Fin (2*n)) : Decidable (Touches es a b) := by
  unfold Touches
  infer_instance

theorem touches_cons {n : Nat} (e : Fin n × Fin n) (es : Edges n) (a b : Fin (2*n)) :
    Touches (e::es) a b ↔ Hit e a b ∨ Touches es a b := by
  constructor
  · rintro ⟨l,mem,hit⟩
    rcases List.mem_cons.mp mem with rfl | later
    · exact Or.inl hit
    · exact Or.inr ⟨l,later,hit⟩
  · rintro (hit | ⟨l,mem,good⟩)
    · exact ⟨e,List.mem_cons_self,hit⟩
    · exact ⟨l,List.mem_cons_of_mem _ mem,good⟩

theorem touches_lift {n : Nat} (es : Edges n) (a b : Fin (2*n)) :
    Touches es a b ↔ (adjacent es (vertex a) (vertex b) ∧ parity a≠parity b) := by
  constructor
  · rintro ⟨e,found,⟨there,par⟩⟩
    rcases there with first | back
    · exact ⟨Or.inl (first.symm ▸ found),par⟩
    · exact ⟨Or.inr (back.symm ▸ found),par⟩
  · rintro ⟨(first | back),neq⟩
    · exact ⟨_,first,⟨Or.inl rfl,neq⟩⟩
    · exact ⟨_,back,⟨Or.inr rfl,neq⟩⟩

theorem mark_entry {n : Nat} (es : Edges n) (old : Matrix (2*n) Bool)
    (w : Fin n → Bool) (a b : Fin (2*n)) :
    mark w old es a b=if Touches es a b then (!(w (vertex a)) && !(w (vertex b))) else old a b := by
  induction es generalizing old with
  | nil =>
    have empty : ¬Touches ([] : Edges n) a b := by simp [Touches]
    simp [mark,empty]
  | cons e rest ih =>
    rw [mark,ih]
    by_cases tail : Touches rest a b
    · have yes := (touches_cons e rest a b).mpr (Or.inr tail)
      simp [tail,yes]
    · by_cases hit : Hit e a b
      · have yes := (touches_cons e rest a b).mpr (Or.inl hit)
        simp [write,tail,hit,yes,live_hit e a b hit w]
      · have no : ¬Touches (e::rest) a b := fun h => ((touches_cons e rest a b).mp h).elim hit tail
        simp [write,hit,tail,no]

def identity (n : Nat) : Matrix (2*n) Bool := fun a b => decide (a=b)

theorem mark_truth {n : Nat} (es : Edges n) (w : Fin n → Bool) (a b : Fin (2*n)) :
    mark w (identity n) es a b=true ↔ (a=b ∨ Lifted (Live es w) a b) := by
  rw [mark_entry]
  by_cases hit : Touches es a b
  · have awake := (touches_lift es a b).mp hit
    have distinct : a≠b := fun eq => awake.2 (congrArg parity eq)
    simp [hit,Lifted,Live,awake.1,awake.2,distinct,Bool.and_eq_true]
  · have no : ¬Lifted (Live es w) a b := fun found => hit ((touches_lift es a b).mpr ⟨found.1.1,found.2⟩)
    simp [identity,hit,no]

def startWires {n : Nat} (s : State n) : Wires s (2*n) :=
  fun a b => if a=b then s.zero.neg else s.zero

theorem start_truth {n : Nat} (s : State n) (w : Fin n → Bool) :
    read s (startWires s) w=identity n := by
  funext a b
  by_cases eq : a=b <;> simp [DeletionWarshallCircuit.read,startWires,identity,eq]

def initOn {n : Nat} (s : State n) (previous : Wires s (2*n)) (es : Edges n) :
    Compiled s (2*n) (fun w => mark w (read s previous w) es) :=
  match es with
  | [] => ⟨s,Keeps.same s,previous,rfl,fun _ => rfl⟩
  | e::rest => by
    let r := DeletionDirectedInit.gate s (use e)
    let updated := write (carry r.kept previous) e r.bit
    let tail := initOn r.state updated rest
    refine ⟨tail.state,r.kept.trans tail.keeps,tail.matrix,tail.guard_eq.trans r.guard_eq,?_⟩
    intro w
    rw [tail.values]
    change mark w (read r.state (write (carry r.kept previous) e r.bit) w) rest=_
    rw [read_write,carry_read,r.bit_correct]
    rfl

def start {n : Nat} (s : State n) (es : Edges n) :
    Compiled s (2*n) (fun w => mark w (identity n) es) := by
  let r := initOn s (startWires s) es
  refine ⟨r.state,r.keeps,r.matrix,r.guard_eq,?_⟩
  intro w
  rw [r.values,start_truth]

theorem initial_symmetry {n : Nat} (s : State n) (es : Edges n) (w : Fin n → Bool) :
    DeletionSymmetricClosure.Symmetric (read (start s es).state (start s es).matrix w) := by
  rw [(start s es).values]
  constructor
  · intro a b
    apply Bool.eq_iff_iff.mpr
    rw [mark_truth,mark_truth]
    have flip : ∀ i j,Lifted (Live es w) i j→Lifted (Live es w) j i :=
      fun _ _ h => ⟨live_symm es w _ _ h.1,Ne.symm h.2⟩
    exact ⟨fun h => h.imp Eq.symm (flip a b),fun h => h.imp Eq.symm (flip b a)⟩
  · intro a
    exact (mark_truth es w a a).mpr (Or.inl rfl)

theorem reachable {n : Nat} (es : Edges n) (w : Fin n → Bool) (a b : Fin (2*n)) :
    run (mark w (identity n) es) (List.finRange (2*n)) a b=true ↔ Joined (Live es w) a b := by
  rw [DeletionWarshall.reachable]
  constructor
  · intro walk
    induction walk with
    | @step i j arc _ _ =>
      rcases (mark_truth es w i j).mp arc with same | lifted
      · exact Or.inl same
      · exact Or.inr (Walk.step lifted rfl rfl)
    | append _ _ left right => exact joined_trans left right
  · rintro (rfl | path)
    · exact Walk.step ((mark_truth es w a a).mpr (Or.inl rfl)) rfl rfl
    · exact DeletionDirectedInit.walk_map (fun i j arc _ _ =>
        ⟨(mark_truth es w i j).mpr (Or.inr arc),rfl,rfl⟩) path

end NPFormal.DeletionParityGraph
