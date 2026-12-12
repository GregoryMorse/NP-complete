import DeletionFallbackSelector
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionBudgetSelection
open DeletionFallbackSelector
open DeletionReachBudget (Mode)

/-- Keep one Pascal row, through the column needed by the direct-enumeration
    gate. Counting candidate rows does not materialize any rejected tape. -/
def binomialRow (last : Nat) : Nat → Vector Nat (last+1)
  | 0 => Vector.ofFn (fun j => if j.val=0 then 1 else 0)
  | n+1 =>
    let prior := binomialRow last n
    Vector.ofFn (fun j =>
      if j.val=0 then 1 else prior[j.val]'j.isLt + prior[j.val-1]'(by omega))

theorem binomial_entry (n last : Nat) (j : Fin (last+1)) :
    (binomialRow last n)[j.val]'j.isLt=SmallOnes.binomial n j.val := by
  induction n generalizing j with
  | zero =>
    obtain ⟨j, fits⟩ := j
    cases j <;> simp [binomialRow,SmallOnes.binomial]
  | succ n ih =>
    obtain ⟨j, fits⟩ := j
    cases j with
    | zero => simp [binomialRow,SmallOnes.binomial]
    | succ j =>
      have high := ih ⟨j+1,fits⟩
      have low := ih ⟨j,by omega⟩
      have step := congrArg (· + (binomialRow last n)[j]'(by omega)) high
      have rest := congrArg (SmallOnes.binomial n (j+1) + ·) low
      simpa [binomialRow,SmallOnes.binomial] using step.trans rest

def directAllowed (s k : Nat) : Bool :=
  decide ((binomialRow (k+1) s)[k+1]≤max 1 (s*s))

theorem direct_allowed_iff (s k : Nat) :
    directAllowed s k=true ↔
      (DeletionDirectBudget.groups (k+1) (DeletionDirectBudget.slots s)).length≤max 1 (s*s) := by
  have size := binomial_entry s (k+1) ⟨k+1,by omega⟩
  change (binomialRow (k+1) s)[k+1]=SmallOnes.binomial s (k+1) at size
  rw [directAllowed,decide_eq_true_eq,size,DeletionDirectBudget.group_count]
  simp [DeletionDirectBudget.slots]

def choose (s k : Nat) (narrow : Bool) (request : BudgetRequest) : Mode :=
  if k<s then
    match request with
    | .binary => .binary
    | .unary => .unary
    | _ => selectBudget (budgetScore s k narrow) (directAllowed s k) request
  else .direct

theorem automatic_minimum (s k : Nat) (narrow : Bool) (active : k<s) :
    let costs := budgetScore s k narrow
    let best := choose s k narrow .auto
    (costs best).LE (costs .binary) ∧ (costs best).LE (costs .unary) ∧
      (directAllowed s k=true → (costs best).LE (costs .direct)) := by
  simpa [choose,active,selectBudget] using
    automatic_budget_minimum (budgetScore s k narrow) (directAllowed s k)

end NPFormal.DeletionBudgetSelection
