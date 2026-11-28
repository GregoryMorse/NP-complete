import DeletionLogic
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionInlinePrefix
open DeletionLogic GadgetSubstitution FunctionalBlocks GuardedPrograms

def uncached {n : Nat} (s : State n) (a b : Wire s.N) : State n :=
  let withEntry := add s .disj a b
  ⟨withEntry.N,withEntry.script,withEntry.zero,withEntry.cache.tail,withEntry.zero_correct,
    fun w c h => withEntry.cache_correct w c (List.mem_of_mem_tail h)⟩

def prefixGate {n : Nat} (s : State n) (a b : Wire s.N) :
    Result s (fun w => a.eval (s.values w) || b.eval (s.values w)) := by
  let t := uncached s a b
  let kept := add_keeps s .disj a b
  refine ⟨t,⟨kept.grows,kept.values⟩,helper s.N 1 0,add_valid s .disj a b,?_⟩
  intro w
  exact (helper_extend (BooleanCells.disj a b) 0 (s.values w)).trans (cell_bit .disj a b (s.values w))

def rowValue {n : Nat} (s : State n) (row : List (Wire s.N)) (w : Fin n → Bool) : Bool :=
  row.any (fun l => l.eval (s.values w))

theorem row_carry {n : Nat} {s t : State n} (h : Keeps s t) (r : List (Wire s.N)) (w : Fin n → Bool) :
    rowValue t (r.map h.wire) w=rowValue s r w := by
  simp [rowValue,List.any_map,Function.comp_def,Keeps.eval]

structure ResultGuard {n : Nat} (s : State n) (goal : (Fin n → Bool) → Bool) where
  state : State n
  keeps : Keeps s state
  truth : ∀ w,state.valid w=(s.valid w && goal w)

def plainRow {n : Nat} (s : State n) (row : List (Wire s.N)) : ResultGuard s (rowValue s row) :=
  ⟨constrain s [row],⟨Nat.le_refl _,fun _ _ => rfl⟩,fun w => by
    rw [constrain_truth]
    simp [rowValue,evaluate,rowTruth,List.any_map,Function.comp_def]⟩

/-- Install a long clause at its position in the script. The prefix gates
    deliberately bypass folding and memoization just like CircuitCNF.clause. -/
def narrowRow {n : Nat} (s : State n) (row : List (Wire s.N)) : ResultGuard s (rowValue s row) :=
  match row with
  | a::b::c::d::rest => by
    let g := prefixGate s a b
    let tail := (c::d::rest).map g.kept.wire
    let out := narrowRow g.state (g.bit::tail)
    refine ⟨out.state,g.kept.trans out.keeps,?_⟩
    intro w
    rw [out.truth,g.guard_eq]
    change (s.valid w && (g.bit.eval (g.state.values w) || rowValue g.state tail w))=
      (s.valid w && (a.eval (s.values w) || (b.eval (s.values w) || rowValue s (c::d::rest) w)))
    rw [g.bit_correct,show rowValue g.state tail w=rowValue s (c::d::rest) w from row_carry g.kept _ _,
      Bool.or_assoc]
  | [] => plainRow s []
  | [a] => plainRow s [a]
  | [a,b] => plainRow s [a,b]
  | [a,b,c] => plainRow s [a,b,c]
termination_by row.length
decreasing_by simp

def carryRows {n : Nat} {s t : State n} (h : Keeps s t) (f : Formula (Fin s.N)) : Formula (Fin t.N) :=
  f.map (List.map h.wire)

theorem rows_carry {n : Nat} {s t : State n} (h : Keeps s t) (f : Formula (Fin s.N)) (w : Fin n → Bool) :
    evaluate .cnf (carryRows h f) (t.values w)=evaluate .cnf f (s.values w) := by
  simp [carryRows,evaluate,rowTruth,List.all_map,Function.comp_def,Keeps.eval]

def narrowRows {n : Nat} (s : State n) (rows : Formula (Fin s.N)) :
    ResultGuard s (fun w => evaluate .cnf rows (s.values w)) :=
  match rows with
  | [] => ⟨s,Keeps.same s,fun _ => by simp [evaluate]⟩
  | r::rest => by
    let first := narrowRow s r
    let tail := narrowRows first.state (carryRows first.keeps rest)
    refine ⟨tail.state,first.keeps.trans tail.keeps,?_⟩
    intro w
    rw [tail.truth,first.truth,rows_carry]
    simp [rowValue,evaluate,rowTruth,List.any_map,Function.comp_def,Bool.and_assoc]
termination_by rows.length
decreasing_by simp [carryRows]

def assertions {n : Nat} (s : State n) (narrow : Bool) (rows : Formula (Fin s.N)) :
    ResultGuard s (fun w => evaluate .cnf rows (s.values w)) :=
  if narrow then narrowRows s rows
  else ⟨constrain s rows,⟨Nat.le_refl _,fun _ _ => rfl⟩,constrain_truth s rows⟩

end NPFormal.DeletionInlinePrefix
