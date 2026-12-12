import PartitionBinaryPlan
import DeletionScriptWidth
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1600000

namespace NPFormal.PartitionBinaryWidth
open DeletionLogic DeletionScriptWidth ValuePrecedenceCircuit PartitionBinaryPlan
open PartitionPrefix PartitionDomains

theorem compare_digit_small {n : Nat} (s : State n) (less equal a b : Wire s.N) (small : Narrow s) :
    Narrow (compareDigit s less equal a b).state := by
  unfold compareDigit
  dsimp only
  repeat' apply calculate_small
  exact small

theorem compare_small {n : Nat} (s : State n) (x y : List (Wire s.N)) (small : Narrow s) :
    Narrow (compareWires s x y).state := by
  match x,y with
  | [],_ => rw [compareWires]; exact small
  | _::_,[] => rw [compareWires]; exact small
  | a::xs,b::ys =>
    rw [compareWires]
    exact compare_digit_small _ _ _ _ _ (compare_small s xs ys small)
termination_by x.length

theorem less_small {n : Nat} (s : State n) (x y : List (Wire s.N)) (width : x.length=y.length)
    (small : Narrow s) : Narrow (lessEqual s x y width).state := by
  unfold lessEqual
  split
  · exact small
  · split
    · exact small
    · exact calculate_small _ _ _ _ (compare_small s _ _ small)

theorem bump_small {n : Nat} (s : State n) (x : List (Wire s.N)) (carry : Wire s.N) (small : Narrow s) :
    Narrow (bumpWires s x carry).state := by
  match x with
  | [] => rw [bumpWires]; exact small
  | a::rest =>
    let bit := calculate s .xor a carry
    let carry' := calculate bit.state .conj (bit.kept.wire a) (bit.kept.wire carry)
    let keeps := bit.kept.trans carry'.kept
    rw [bumpWires]
    exact bump_small carry'.state (rest.map keeps.wire) carry'.bit
      (calculate_small _ _ _ _ (calculate_small _ _ _ _ small))
termination_by x.length
decreasing_by simp

theorem select_bit_small {n : Nat} (s : State n) (c a b : Wire s.N) (small : Narrow s) :
    Narrow (selectBit s c a b).state := by
  unfold selectBit
  dsimp only
  repeat' apply calculate_small
  exact small

theorem select_small {n : Nat} (s : State n) (c : Wire s.N) (x y : List (Wire s.N)) (small : Narrow s) :
    Narrow (selectWires s c x y).state := by
  match x,y with
  | [],_ => rw [selectWires]; exact small
  | _::_,[] => rw [selectWires]; exact small
  | a::xs,b::ys =>
    let first := selectBit s c a b
    rw [selectWires]
    exact select_small first.state (first.kept.wire c) (xs.map first.kept.wire)
      (ys.map first.kept.wire) (select_bit_small _ _ _ _ small)
termination_by x.length
decreasing_by simp

theorem max_small {n : Nat} (s : State n) (x y : List (Wire s.N)) (width : x.length=y.length)
    (small : Narrow s) : Narrow (maximum s x y width).state := by
  unfold maximum
  split
  · exact small
  · split
    · exact small
    · split
      · exact small
      · exact select_small _ _ _ _ (less_small s x y width small)

theorem differences_small {n : Nat} (s : State n) (x y : List (Wire s.N)) (small : Narrow s) :
    Narrow (differences s x y).state := by
  match x,y with
  | [],_ => rw [differences]; exact small
  | _::_,[] => rw [differences]; exact small
  | a::xs,b::ys =>
    let first := calculate s .xor a b
    rw [differences]
    exact differences_small first.state (xs.map first.kept.wire) (ys.map first.kept.wire)
      (calculate_small _ _ _ _ small)
termination_by x.length
decreasing_by simp

theorem assertion_small {n : Nat} (s : State n) (r : List (Wire s.N)) (small : Narrow s) :
    Narrow (assertRow s true r).state :=
  narrow_all _ _ small

theorem each_small {A : Type} {n : Nat} {test : A → (Fin n → Bool) → Bool}
    (step : ∀ (s : State n) a,DeletionInlinePrefix.ResultGuard s (test a))
    (preserves : ∀ s a,Narrow s→Narrow (step s a).state) (s : State n) (xs : List A) (small : Narrow s) :
    Narrow (each step s xs).state := by
  induction xs generalizing s with
  | nil => exact small
  | cons a rest ih => exact ih _ (preserves s a small)

theorem domain_small {n : Nat} (k : Nat) (positive : 0<k) (s : State (total n k)) (i : Fin n)
    (small : Narrow s) : Narrow (domainGuard k positive true s i).state :=
  narrow_all _ _ small

theorem prefix_small {n : Nat} (k : Nat) (s : State (total n k)) (rail : List (Wire s.N))
    (width : rail.length=bits k) (i : Fin n) (small : Narrow s) :
    Narrow (prefixGuard k s true rail width i).state := by
  unfold prefixGuard
  dsimp only
  apply assertion_small
  apply less_small
  exact bump_small _ _ _ small

theorem run_small {n : Nat} (k : Nat) (s : State (total n k)) (j : Nat)
    (rail : List (Wire s.N)) (width : rail.length=bits k)
    (law : ∀ w,WordCircuits.value (DeletionUnaryBudget.readList s rail w)=prefixMaximum (rawWord k w) j)
    (small : Narrow s) : Narrow (runPrefix k true s j rail width law).state := by
  rw [runPrefix]
  split
  · rename_i live
    have first := prefix_small k s rail width ⟨j,live⟩ small
    dsimp only
    split
    · apply run_small k
      exact max_small _ _ _ _ first
    · exact first
  · exact small
termination_by n-j
decreasing_by omega

theorem pair_small {n : Nat} (k : Nat) (s : State (total n k)) (p : Fin n × Fin n) (small : Narrow s) :
    Narrow (pairGuard k true s p).state :=
  assertion_small _ _ (differences_small _ _ _ small)

theorem compile_small (p : CliquePartitionWords.Instance) (k : Nat) (positive : 0<k) :
    Narrow (compile p k positive true).state := by
  unfold compile
  dsimp only
  apply each_small _ (pair_small k)
  unfold initialPrefix
  apply run_small
  exact each_small _ (domain_small k positive) _ _ (init_small _)

end NPFormal.PartitionBinaryWidth
