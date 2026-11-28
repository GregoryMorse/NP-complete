import DeletionBinaryBudget
import DeletionInlinePrefix
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionReachBudget
open TightCoverBudget DeletionLogic DeletionInlinePrefix GadgetSubstitution

inductive Mode where | direct | unary | binary

structure Prepared (n k : Nat) where
  state : State n
  valid : ∀ w,state.valid w=true ↔ selectedCount w≤k

theorem slots_bound {n : Nat} (w : Fin n → Bool) : selectedCount w≤n := by
  simpa only [selectedCount,List.length_finRange] using (List.length_filter_le w (List.finRange n))

def liftInput {n : Nat} (s : State n) (l : Literal n) : Wire s.N :=
  if l.positive then input s l.index else (input s l.index).neg

theorem lift_input_eval {n : Nat} (s : State n) (l : Literal n) (w : Fin n → Bool) :
    (liftInput s l).eval (s.values w)=l.eval w := by
  unfold liftInput Literal.eval
  split <;> simp [input_values]

def directRows (n k : Nat) (s : State n) : Formula (Fin s.N) :=
  let cs : List (List (Literal n)) := (DeletionDirectBudget.output n k).clauses
  cs.map (List.map (liftInput s))

theorem direct_rows_truth (n k : Nat) (s : State n) (w : Fin n → Bool) :
    evaluate .cnf (directRows n k s) (s.values w)=true ↔ selectedCount w≤k := by
  let f := DeletionDirectBudget.output n k
  have truth := (PalomarBridge.satisfied_iff_all f w).symm.trans (DeletionDirectBudget.valid n k w)
  let cs : List (List (Literal n)) := f.clauses
  change evaluate .cnf (cs.map (List.map (liftInput s))) (s.values w)=true ↔ _
  simp only [evaluate,rowTruth,List.all_map,List.map_map,Function.comp_def,lift_input_eval,
    List.any_map,id_eq]
  exact truth

def addCount {n : Nat} (s : State n) (k : Nat) (narrow : Bool) (rows : Formula (Fin s.N))
    (prior : ∀ w,s.valid w=true)
    (meaning : ∀ w,evaluate .cnf rows (s.values w)=true ↔ selectedCount w≤k) : Prepared n k := by
  let guards := assertions s narrow rows
  refine ⟨guards.state,?_⟩
  intro w
  rw [guards.truth,prior w,Bool.true_and]
  exact meaning w

def direct (n k : Nat) (narrow : Bool) : Prepared n k := by
  let s := init n
  let rows := DeletionClauseLogic.normalize s.zero (directRows n k s)
  apply addCount s k narrow rows (DeletionBinaryBudget.initial_valid n)
  intro w
  rw [show evaluate .cnf rows (s.values w)=evaluate .cnf (directRows n k s) (s.values w) from
    DeletionClauseLogic.normalized_truth _ _ _ (s.zero_eval w)]
  exact direct_rows_truth n k s w

def binary (n k : Nat) (narrow : Bool) (bound : k≤n) : Prepared n k := by
  let counter := DeletionBinaryTree.compile n
  let rows := DeletionBinaryBudget.comparison counter.state counter.out.bits k
  apply addCount counter.state k narrow rows
  · intro w
    rw [counter.guard_eq]
    exact DeletionBinaryBudget.initial_valid n w
  · intro w
    have wide : counter.out.bits.length=BinaryWidths.width n :=
      counter.out.width.trans (congrArg _ (DeletionBinaryTree.mass n))
    have fits : k<2^counter.out.bits.length := by rw [wide]; exact Nat.lt_of_le_of_lt bound (BinaryWidths.fits n)
    have law := DeletionBinaryBudget.comparison_truth counter.state counter.out.bits k fits w
    change _ ↔ counter.out.value w≤k at law
    rw [law,DeletionBinaryTree.sum n w]

def prepare (n k : Nat) (mode : Mode) (narrow : Bool) : Prepared n k :=
  if small : k<n then
    match mode with
    | .direct => direct n k narrow
    | .unary => ⟨DeletionUnaryBudget.compile n k,DeletionUnaryBudget.valid n k⟩
    | .binary => binary n k narrow (Nat.le_of_lt small)
  else
    ⟨init n,fun w => ⟨fun _ => Nat.le_trans (slots_bound w) (Nat.le_of_not_gt small),
      fun _ => DeletionBinaryBudget.initial_valid n w⟩⟩

end NPFormal.DeletionReachBudget
