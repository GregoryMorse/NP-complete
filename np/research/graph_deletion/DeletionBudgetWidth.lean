import DeletionScriptWidth
import DeletionReachBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionBudgetWidth
open DeletionLogic DeletionScriptWidth DeletionUnaryBudget DeletionBinaryAdder

theorem step_small {n : Nat} (s : State n) (previous : List (Wire s.N)) (x : Wire s.N) (j : Nat)
    (small : Narrow s) : Narrow (stepBit s previous x j).state := by
  let meet := calculate s .conj (readAt s previous (j-1)) x
  change Narrow (calculate meet.state .disj (meet.kept.wire (readAt s previous j)) meet.bit).state
  exact calculate_small _ _ _ _ (calculate_small s _ _ _ small)

theorem row_small {n : Nat} (s : State n) (previous : List (Wire s.N)) (x : Wire s.N) (js : List Nat)
    (small : Narrow s) : Narrow (compileRow s previous x js).state := by
  induction js generalizing s with
  | nil => rw [compileRow]; exact small
  | cons j rest ih =>
    let p := stepBit s previous x j
    rw [compileRow]
    exact ih p.state _ _ (step_small s previous x j small)

theorem guard_small {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (x : Fin n)
    (small : Narrow p.state) : Narrow (addGuard p x) := by
  unfold addGuard
  split
  · exact exclude_small _ _ _ small
  · exact small

theorem next_small {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (x : Fin n)
    (small : Narrow p.state) : Narrow (next p x).state := by
  exact row_small _ _ _ _ (guard_small p x small)

theorem run_small {n k : Nat} {xs : List (Fin n)} (p : Prefix k xs) (rest : List (Fin n))
    (small : Narrow p.state) : Narrow (run p rest) := by
  induction rest generalizing xs with
  | nil => rw [run]; exact small
  | cons x rest ih =>
    cases rest with
    | nil => rw [run]; exact guard_small p x small
    | cons y tail => rw [run]; exact ih (next p x) (next_small p x small)

theorem unary_small (n k : Nat) : Narrow (DeletionUnaryBudget.compile n k) :=
  run_small (start n k) (List.finRange n) (init_small n)

theorem carry_small {n : Nat} (s : State n) (a b p c : Wire s.N) (small : Narrow s) :
    Narrow (emitCarry s a b p c).state := by
  let x := calculate s .conj a b
  let y := calculate x.state .conj (x.kept.wire p) (x.kept.wire c)
  change Narrow (calculate y.state .disj (y.kept.wire x.bit) y.bit).state
  exact calculate_small _ _ _ _ (calculate_small _ _ _ _ (calculate_small s _ _ _ small))

theorem digit_small {n : Nat} (s : State n) (a b c : Wire s.N) (produceCarry : Bool) (small : Narrow s) :
    Narrow (digit s a b c produceCarry).state := by
  let p := calculate s .xor a b
  let out := calculate p.state .xor p.bit (p.kept.wire c)
  have sum : Narrow out.state := calculate_small _ _ _ _ (calculate_small s _ _ _ small)
  cases produceCarry
  · exact sum
  · exact carry_small _ _ _ _ _ sum

theorem ripple_small {n : Nat} (s : State n) (a b : List (Wire s.N)) (c : Wire s.N) (k : Nat)
    (small : Narrow s) : Narrow (ripple s a b c k).state := by
  induction k generalizing s with
  | zero => rw [ripple]; exact small
  | succ k ih =>
    let h := digit s (readAt s a 0) (readAt s b 0) c (decide (0<k))
    rw [ripple]
    exact ih h.state _ _ _ (digit_small s _ _ _ _ small)

open DeletionBinaryTree (Word merge level reduce)

theorem merge_small {n : Nat} (s : State n) (a b : Word s) (small : Narrow s) :
    Narrow (merge s a b).state :=
  ripple_small s _ _ _ _ small

theorem level_small {n : Nat} (s : State n) (xs : List (Word s)) (small : Narrow s) :
    Narrow (level s xs).state := by
  match xs with
  | [] => rw [level]; exact small
  | [_] => rw [level]; exact small
  | a::b::rest =>
    let t := merge s a b
    rw [level]
    exact level_small t.state (rest.map (Word.lift t.keep)) (merge_small s a b small)
termination_by xs.length
decreasing_by simp; omega

theorem reduce_small {n : Nat} (s : State n) (xs : List (Word s)) (small : Narrow s) :
    Narrow (reduce s xs).state := by
  match xs with
  | [] => rw [reduce]; exact small
  | [_] => rw [reduce]; exact small
  | a::b::rest =>
    let t := level s (a::b::rest)
    rw [reduce]
    exact reduce_small t.state t.outputs (level_small s _ small)
termination_by xs.length
decreasing_by
  have shape := (level s (a::b::rest)).length_eq
  simp only [List.length_cons] at shape ⊢
  omega

theorem direct_small (n k : Nat) : Narrow (DeletionReachBudget.direct n k true).state :=
  narrow_all (init n) _ (init_small n)

theorem binary_small (n k : Nat) (bound : k≤n) :
    Narrow (DeletionReachBudget.binary n k true bound).state := by
  let counter := DeletionBinaryTree.compile n
  have prior : Narrow counter.state := reduce_small (init n) _ (init_small n)
  exact narrow_all counter.state _ prior

theorem prepare_small (n k : Nat) (mode : DeletionReachBudget.Mode) :
    Narrow (DeletionReachBudget.prepare n k mode true).state := by
  unfold DeletionReachBudget.prepare
  split
  · rename_i active
    cases mode
    · exact direct_small n k
    · exact unary_small n k
    · exact binary_small n k (Nat.le_of_lt active)
  · exact init_small n

end NPFormal.DeletionBudgetWidth
