import DeletionCycleGraph
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCycleStack
open DeletionBoundedSearch DeletionCycleSearch DeletionCycleGraph

/-- Each frame holds the unexamined suffix of an adjacency iterator.
    Ending an iterator pops its frame without consuming an examination. -/
def run {Job Row : Type} (expand : Job → Step Job Row) (fuel : Nat)
    (stack : List (List Job)) : Option (List Row) :=
  match stack with
  | [] => some []
  | []::rest => run expand fuel rest
  | (job::siblings)::rest =>
    match fuel with
    | 0 => none
    | f+1 =>
      let current := expand job
      (run expand f (current.children::siblings::rest)).map (fun rows => current.hit.toList++rows)
termination_by (fuel,stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

theorem flatten_scan {Job Row : Type} (expand : Job → Step Job Row) (fuel : Nat) (stack : List (List Job)) :
    run expand fuel stack=scan expand fuel stack.flatten := by
  match stack with
  | [] =>
    rw [run]
    cases fuel <;> rfl
  | []::rest =>
    rw [run]
    exact flatten_scan expand fuel rest
  | (job::siblings)::rest =>
    match fuel with
    | 0 => rw [run]; rfl
    | f+1 =>
      rw [run,flatten_scan expand f ((expand job).children::siblings::rest)]
      rfl
termination_by (fuel,stack.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (Nat.lt_succ_self _)

def frames {n m : Nat} (out : Neighbors n m) : List (List (Task n m)) :=
  (List.finRange n).map (fun a => requests out (start a))

theorem root_stack {n m : Nat} (out : Neighbors n m) (kind : Kind) (fuel : Nat) :
    run (expand out kind) fuel (frames out)=enumerate out kind fuel := by
  rw [flatten_scan]
  rfl

theorem production_stack {n : Nat} (es : Edges n) (kind : Kind) :
    run (expand (adjacency kind es) kind) (limit n es.length) (frames (adjacency kind es))=rawRows kind es :=
  root_stack _ kind _

end NPFormal.DeletionCycleStack
