import NormalizedGrowCheck
import RawColorCNF
import DeletionBinaryBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NormalizedColorTape
open GadgetSubstitution FunctionalBlocks GuardedPrograms
open NormalizedWordGates (number)
open RawColorGates (Wire)

structure Tape (n width : Nat) (narrow : Bool) where
  dim : Nat
  script : Script n dim
  zero : Wire dim
  increments : List (List (Wire dim))
  arity : ∀ row∈increments,row.length=width+1
  off : ∀ w,zero.eval ((program script).eval w)=false
  bounded : narrow=true → Bounded script 3

def Tape.world {n width : Nat} {narrow : Bool} (s : Tape n width narrow) (w : Fin n → Bool) : Fin s.dim → Bool :=
  (program s.script).eval w

def Tape.history {n width : Nat} {narrow : Bool} (s : Tape n width narrow) (w : Fin n → Bool) : List Nat :=
  s.increments.map (fun row => number row (s.world w))

abbrev append {n width dim : Nat} {narrow : Bool} (s : Tape n width narrow) (extra : Script s.dim dim)
    (small : narrow=true → Bounded extra 3) : Tape n width narrow :=
  ⟨dim,concat s.script extra,liftLiteral extra s.zero,s.increments.map (List.map (liftLiteral extra)),by
    intro row belongs
    obtain ⟨old,present,rfl⟩ := List.mem_map.mp belongs
    simpa only [List.length_map] using s.arity old present,
    fun w => by rw [concat_program,Program.concat_eval,liftLiteral_eval]; exact s.off w,
    fun h => concat_bounded _ _ 3 (s.bounded h) (small h)⟩

theorem append_world {n width dim : Nat} {narrow : Bool} (s : Tape n width narrow) (extra : Script s.dim dim)
    (small : narrow=true → Bounded extra 3) (w : Fin n → Bool) :
    (append s extra small).world w=(program extra).eval (s.world w) := by
  simp [Tape.world,append,concat_program,Program.concat_eval]

theorem append_history {n width dim : Nat} {narrow : Bool} (s : Tape n width narrow) (extra : Script s.dim dim)
    (small : narrow=true → Bounded extra 3) (w : Fin n → Bool) :
    (append s extra small).history w=s.history w := by
  have align (row : List (Wire s.dim)) :
      number (row.map (liftLiteral extra)) ((append s extra small).world w)=number row (s.world w) := by
    rw [append_world]
    simp [number,NormalizedWordGates.bits,List.map_map,Function.comp_def]
  simp [Tape.history,append,List.map_map,Function.comp_def,align,Tape.world,concat_program,Program.concat_eval,
    number,NormalizedWordGates.bits]

theorem append_valid {n width dim : Nat} {narrow : Bool} (s : Tape n width narrow) (extra : Script s.dim dim)
    (small : narrow=true → Bounded extra 3) (w : Fin n → Bool) :
    valid (append s extra small).script w=(valid s.script w && valid extra (s.world w)) :=
  concat_valid s.script extra w

abbrev Input (p : RawColorWords.Instance) := Fin (RawColorWords.dimension p) → Bool
abbrev RawTape (p : RawColorWords.Instance) (narrow : Bool) :=
  Tape (RawColorWords.dimension p) (RawColorWords.bits p.palette) narrow

def row (p : RawColorWords.Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) : List (Wire s.dim) :=
  (List.finRange (RawColorWords.bits p.palette)).map (fun b =>
    liftLiteral s.script ⟨(RawColorWords.index p).encode (v,b),true⟩)

theorem row_number (p : RawColorWords.Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p) :
    number (row p s v) (s.world w)=RawColorWords.read p w v := by
  have read (b : Fin (RawColorWords.bits p.palette)) :
      (liftLiteral s.script ⟨(RawColorWords.index p).encode (v,b),true⟩).eval (s.world w)=
        w ((RawColorWords.index p).encode (v,b)) := liftLiteral_eval s.script _ w
  simp [row,number,NormalizedWordGates.bits,List.map_map,Function.comp_def,read,
    RawColorWords.read,List.finRange,List.map_ofFn,DeletionBinaryBudget.encode_ofFn]

def guard (p : RawColorWords.Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) : RawTape p narrow :=
  let check := NormalizedGrowCheck.check narrow (row p s v) s.zero s.increments (by
    intro r belongs
    simpa [row] using s.arity r belongs)
  append s check.script check.bounded

theorem guard_valid (p : RawColorWords.Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p) :
    valid (guard p s v).script w=true ↔ valid s.script w=true ∧
      (RawColorWords.read p w v=0 ∨ RawColorWords.read p w v∈s.history w) := by
  unfold guard
  rw [append_valid]
  have good := NormalizedGrowCheck.Check.valid_eq (NormalizedGrowCheck.check narrow (row p s v) s.zero s.increments (by
    intro r belongs
    simpa [row] using s.arity r belongs)) (s.world w) (s.off w)
  rw [good,row_number,Bool.and_eq_true,
      Bool.or_eq_true_iff,decide_eq_true_eq]
  simp only [Tape.history,List.any_eq_true,decide_eq_true_eq,List.mem_map]

theorem guard_history (p : RawColorWords.Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p) :
    (guard p s v).history w=s.history w := by
  unfold guard
  exact append_history _ _ _ _

def remember (p : RawColorWords.Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) : RawTape p narrow := by
  let inc := NormalizedWordGates.increment (row p s v) s.zero
  let next := append s (.pure inc.program) (fun _ => WordCircuits.bounded _ _)
  refine { next with increments := next.increments++[inc.sums], arity := ?_ }
  intro r belongs
  rcases List.mem_append.mp belongs with prev | last
  · exact next.arity r prev
  · obtain rfl := List.mem_singleton.mp last
    exact (NormalizedWordGates.increment_length (row p s v) s.zero).trans
      (congrArg (· + 1) (by simp [row]))

theorem remember_valid (p : RawColorWords.Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p) :
    valid (remember p s v).script w=valid s.script w := by
  change valid (concat s.script (.pure (NormalizedWordGates.increment (row p s v) s.zero).program)) w=_
  rw [concat_valid]
  exact Bool.and_true _

theorem remember_history (p : RawColorWords.Instance) {narrow : Bool} (s : RawTape p narrow) (v : Fin p.graph.n) (w : Input p) :
    (remember p s v).history w=s.history w++[RawColorWords.read p w v+1] := by
  let inc := NormalizedWordGates.increment (row p s v) s.zero
  let next := append s (.pure inc.program) (fun _ => WordCircuits.bounded _ _)
  change (next.increments++[inc.sums]).map (fun r => number r (next.world w))=_
  rw [List.map_append]
  have old := append_history s (.pure inc.program) (fun _ => WordCircuits.bounded _ _) w
  change next.increments.map (fun r => number r (next.world w))=s.history w at old
  rw [old]
  have latest : number inc.sums (next.world w)=RawColorWords.read p w v+1 := by
    rw [show next.world w=inc.program.eval (s.world w) from append_world ..]
    exact (NormalizedWordGates.increment_correct (row p s v) s.zero (s.world w) (s.off w)).trans
      (congrArg (· + 1) (row_number p s v w))
  rw [List.map_cons,List.map_nil,latest]

end NPFormal.NormalizedColorTape
