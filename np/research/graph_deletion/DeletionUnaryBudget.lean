import DeletionLogic
import DeletionDirectBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionUnaryBudget
open DeletionLogic TightCoverBudget GadgetSubstitution FunctionalBlocks

def readAt {n : Nat} (s : State n) (xs : List (Wire s.N)) (j : Nat) : Wire s.N :=
  xs[j]?.getD s.zero

def readList {n : Nat} (s : State n) (xs : List (Wire s.N)) (w : Fin n → Bool) : List Bool :=
  xs.map (fun l => l.eval (s.values w))

theorem readAt_list {n : Nat} (s : State n) (xs : List (Wire s.N)) (j : Nat) (w : Fin n → Bool) :
    (readAt s xs j).eval (s.values w)=(readList s xs w)[j]?.getD false := by
  unfold readList readAt
  rw [List.getElem?_map]
  cases xs[j]? <;> simp

theorem readList_carry {n : Nat} {s t : State n} (h : Keeps s t) (xs : List (Wire s.N)) (w : Fin n → Bool) :
    readList t (xs.map h.wire) w=readList s xs w := by
  simp [readList,List.map_map,Function.comp_def,Keeps.eval]

def thresholdStep (old below bit : Bool) : Bool := old || (below && bit)

theorem threshold_step (c : Nat) (j : Nat) (b : Bool) :
    thresholdStep (decide (j≤c)) (decide (j-1≤c)) b=decide (j≤c+b.toNat) := by
  cases b
  · simp [thresholdStep]
  · apply Bool.eq_iff_iff.mpr
    simp [thresholdStep,Bool.or_eq_true_iff]
    omega

def stepBit {n : Nat} (s : State n) (previous : List (Wire s.N)) (x : Wire s.N) (j : Nat) :
    Result s (fun w => thresholdStep ((readAt s previous j).eval (s.values w))
      ((readAt s previous (j-1)).eval (s.values w)) (x.eval (s.values w))) := by
  let pair := calculate s .conj (readAt s previous (j-1)) x
  let bit := calculate pair.state .disj (pair.kept.wire (readAt s previous j)) pair.bit
  refine ⟨bit.state,pair.kept.trans bit.kept,bit.bit,bit.guard_eq.trans pair.guard_eq,?_⟩
  intro w
  rw [bit.bit_correct,pair.kept.eval,pair.bit_correct]
  rfl

structure Batch {n : Nat} (s : State n) (spec : (Fin n → Bool) → List Bool) where
  state : State n
  keep : Keeps s state
  bits : List (Wire state.N)
  preflight : state.valid=s.valid
  reads : ∀ w,readList state bits w=spec w

def thresholdBits {n : Nat} (s : State n) (previous : List (Wire s.N)) (x : Wire s.N) (js : List Nat)
    (w : Fin n → Bool) : List Bool :=
  js.map (fun j => thresholdStep ((readAt s previous j).eval (s.values w))
    ((readAt s previous (j-1)).eval (s.values w)) (x.eval (s.values w)))

def compileRow {n : Nat} (s : State n) (previous : List (Wire s.N)) (x : Wire s.N) (js : List Nat) :
    Batch s (thresholdBits s previous x js) := by
  cases js with
  | nil => exact ⟨s,Keeps.same s,[],rfl,fun _ => rfl⟩
  | cons j rest =>
    let first := stepBit s previous x j
    let tail := compileRow first.state (previous.map first.kept.wire) (first.kept.wire x) rest
    refine ⟨tail.state,first.kept.trans tail.keep,tail.keep.wire first.bit::tail.bits,
      tail.preflight.trans first.guard_eq,?_⟩
    intro w
    change (tail.keep.wire first.bit).eval (tail.state.values w)::readList tail.state tail.bits w =
      _ :: thresholdBits s previous x rest w
    rw [tail.keep.eval,first.bit_correct,tail.reads]
    congr 1
    unfold thresholdBits
    simp only [readAt_list,readList_carry,Keeps.eval]
termination_by js.length

def count {n : Nat} (xs : List (Fin n)) (w : Fin n → Bool) : Nat := (xs.filter w).length

theorem count_append {n : Nat} (xs : List (Fin n)) (x : Fin n) (w : Fin n → Bool) :
    count (xs++[x]) w=count xs w+(w x).toNat := by
  cases value : w x <;> simp [count,List.filter_append,value]

def expected {n : Nat} (k : Nat) (xs : List (Fin n)) (w : Fin n → Bool) : List Bool :=
  (List.range (min k xs.length+1)).map (fun j => decide (j≤count xs w))

structure Prefix {n : Nat} (k : Nat) (xs : List (Fin n)) where
  state : State n
  row : List (Wire state.N)
  has_row : ∀ w,readList state row w=expected k xs w
  budget : ∀ w,state.valid w=true ↔ count xs w≤k

theorem row_length {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) :
    p.row.length=min k xs.length+1 := by
  have sizes := congrArg List.length (p.has_row (fun _ => false))
  simpa [readList,expected] using sizes

theorem row_value {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (j : Nat) (within : j≤k)
    (w : Fin n → Bool) :
    (readAt p.state p.row j).eval (p.state.values w)=decide (j≤count xs w) := by
  rw [readAt_list,p.has_row]
  unfold expected
  rw [List.getElem?_map]
  by_cases existsSlot : j < min k xs.length + 1
  · rw [List.getElem?_range existsSlot]
    rfl
  · have off : (List.range (min k xs.length+1))[j]?=none :=
      List.getElem?_eq_none (by simpa using existsSlot)
    rw [off]
    change false=decide (j≤count xs w)
    have cap : count xs w≤xs.length := List.length_filter_le _ _
    simp only [Nat.lt_succ_iff, Nat.le_min,not_and] at existsSlot
    have high := existsSlot within
    simp only [Bool.false_eq,decide_eq_false_iff_not]
    omega

def start (n k : Nat) : Prefix (n:=n) k [] where
  state := init n
  row := [(init n).zero.neg]
  has_row w := by
    simp [expected,count,readList]
  budget _ := by simp [State.valid,init,GuardedPrograms.valid,GuardedPrograms.guards,
    evaluate,Program.eval,count,substitute]

def addGuard {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (x : Fin n) : State n :=
  if k < p.row.length then
    excludeBoth p.state (readAt p.state p.row k) (input p.state x)
  else p.state

theorem addGuard_budget {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (x : Fin n)
    (w : Fin n → Bool) : (addGuard p x).valid w=true ↔ count (xs++[x]) w≤k := by
  have cap := p.budget w
  unfold addGuard
  split
  · rw [exclude_truth,row_value p k (Nat.le_refl _),input_values,count_append]
    cases b : w x <;>
      simp [b,Bool.and_eq_true,cap,decide_eq_false_iff_not] <;> omega
  · rename_i no
    have len := row_length p
    have old : count xs w≤xs.length := List.length_filter_le _ _
    have safe : xs.length+1≤k := by omega
    have later : count (xs++[x]) w≤k := by
      rw [count_append]
      cases w x <;> simp <;> omega
    simp [cap,later,show count xs w≤k by omega]

/-- The guard changes only the assertion list. Return its new state together
    with the old wire inventory lifted through the identity on wire numbers. -/
theorem guardKeeps {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (x : Fin n) :
    Keeps p.state (addGuard p x) := by
  unfold addGuard
  split
  · exact ⟨Nat.le_refl _,fun _ _ => rfl⟩
  · exact Keeps.same _

def next {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (x : Fin n) : Prefix k (xs++[x]) := by
  let s := addGuard p x
  let kept := guardKeeps p x
  let limit := min k (xs++[x]).length
  let indices := (List.range limit).map Nat.succ
  let batch := compileRow s (p.row.map kept.wire) (input s x) indices
  refine ⟨batch.state,batch.state.zero.neg::batch.bits,?_,fun w => ?_⟩
  · intro w
    change (batch.state.zero.neg.eval (batch.state.values w))::readList batch.state batch.bits w=_
    rw [eval_neg,show batch.state.zero.eval (batch.state.values w)=false from batch.state.zero_correct w,batch.reads]
    rw [expected,List.range_succ_eq_map,List.map_cons]
    simp only [Bool.not_false,Nat.zero_le,decide_true]
    congr 1
    unfold thresholdBits
    apply List.map_congr_left
    intro j found
    have atMost : j≤k := by
      obtain ⟨i,present,rfl⟩ := List.mem_map.mp found
      have less := List.mem_range.mp present
      dsimp [limit] at less
      omega
    simp only [readAt_list,readList_carry]
    rw [←readAt_list,←readAt_list,row_value p j atMost,row_value p (j-1) (by omega),
      input_values,threshold_step,count_append]
  · rw [batch.preflight]
    exact addGuard_budget p x w

/-- Python emits the last overflow test without building another counter row. -/
def run {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) : List (Fin n) → State n
  | [] => p.state
  | [x] => addGuard p x
  | x::y::tail => run (next p x) (y::tail)

theorem run_budget {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (rest : List (Fin n)) (w : Fin n → Bool) :
    (run p rest).valid w=true ↔ count (xs++rest) w≤k := by
  induction rest generalizing xs with
  | nil => simpa [run] using p.budget w
  | cons x rest ih =>
    cases rest with
    | nil => exact addGuard_budget p x w
    | cons y tail => simpa [run,List.append_assoc] using ih (next p x)

def compile (n k : Nat) : State n := run (start n k) (List.finRange n)

theorem valid (n k : Nat) (w : Fin n → Bool) :
    (compile n k).valid w=true ↔ selectedCount w≤k :=
  run_budget (start n k) (List.finRange n) w

def output (n k : Nat) : CNF := GuardedPrograms.output (compile n k).script

def witnesses (n k : Nat) :
    WitnessEquiv {w // selectedCount (n:=n) w≤k} (Solutions satProblem (output n k)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => (valid n k w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (compile n k).script)

end NPFormal.DeletionUnaryBudget
