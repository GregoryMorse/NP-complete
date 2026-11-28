import NPFormal.Numeric.RadixWidths
import Init.Data.List.Sort.Lemmas
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RadixOrder

structure Digit where
  radix : Nat
  coefficient : Nat
  nontrivial : 1<radix

def value : List Digit → Nat
  | [] => 0
  | digit :: rest => digit.coefficient+digit.radix*value rest

def Before (first second : Digit) : Prop :=
  (first.radix-1)*second.coefficient≤(second.radix-1)*first.coefficient

theorem before_trans (a b c : Digit) (ab : Before a b) (bc : Before b c) : Before a c := by
  unfold Before at ab bc ⊢
  have positive : 0<b.radix-1 := by have bound := b.nontrivial; omega
  apply Nat.le_of_mul_le_mul_left _ positive
  calc
    (b.radix-1)*((a.radix-1)*c.coefficient) =
        (a.radix-1)*((b.radix-1)*c.coefficient) := by ac_rfl
    _ ≤ (a.radix-1)*((c.radix-1)*b.coefficient) := Nat.mul_le_mul_left _ bc
    _ = (c.radix-1)*((a.radix-1)*b.coefficient) := by ac_rfl
    _ ≤ (c.radix-1)*((b.radix-1)*a.coefficient) := Nat.mul_le_mul_left _ ab
    _ = (b.radix-1)*((c.radix-1)*a.coefficient) := by ac_rfl

theorem before_total (a b : Digit) : Before a b ∨ Before b a :=
  Nat.le_total _ _

def prior (a b : Digit) : Bool :=
  decide ((a.radix-1)*b.coefficient≤(b.radix-1)*a.coefficient)

theorem prior_correct (a b : Digit) : prior a b=true ↔ Before a b := decide_eq_true_iff

def sort (digits : List Digit) : List Digit := digits.mergeSort prior

theorem sorted (digits : List Digit) : (sort digits).Pairwise Before := by
  have h := List.pairwise_mergeSort (le:=prior)
    (fun a b c ab bc => (prior_correct _ _).mpr
      (before_trans a b c ((prior_correct _ _).mp ab) ((prior_correct _ _).mp bc)))
    (fun a b => by
      rcases before_total a b with ab|ba
      · simp [(prior_correct a b).mpr ab]
      · simp [(prior_correct b a).mpr ba]) digits
  exact h.imp (fun comparison => (prior_correct _ _).mp comparison)

theorem permutation (digits : List Digit) : (sort digits).Perm digits :=
  List.mergeSort_perm digits prior

theorem exchange (a b : Digit) (tail : List Digit) (earlier : Before a b) :
    value (a::b::tail)≤value (b::a::tail) :=
  RadixWidths.exchange_with_tail a.radix b.radix a.coefficient b.coefficient (value tail)
    (Nat.lt_trans (by decide) a.nontrivial) (Nat.lt_trans (by decide) b.nontrivial) earlier

private theorem prepend_mono (digit : Digit) {a b : List Digit} (bound : value a≤value b) :
    value (digit::a)≤value (digit::b) :=
  Nat.add_le_add_left (Nat.mul_le_mul_left digit.radix bound) digit.coefficient

theorem move_to_front (digit : Digit) (pre post : List Digit)
    (comeFirst : ∀ d∈pre, Before digit d) :
    value (digit::(pre++post))≤value (pre++digit::post) := by
  induction pre with
  | nil => exact Nat.le_refl _
  | cons next rest ih =>
    have step := exchange digit next (rest++post) (comeFirst next (by simp))
    have tail := ih (fun d found => comeFirst d (List.mem_cons_of_mem _ found))
    exact Nat.le_trans step (prepend_mono next tail)

/-- The local exchange decreases the full objective when a leading digit
    moves past a prefix. Inducting on the sorted order proves global optimality
    over all permutations, including ties and repeated digits. -/
theorem optimal_of_sorted (sortedDigits candidate : List Digit)
    (ordered : sortedDigits.Pairwise Before) (perm : sortedDigits.Perm candidate) :
    value sortedDigits≤value candidate := by
  induction sortedDigits generalizing candidate with
  | nil => exact Nat.zero_le _
  | cons first rest ih =>
    have parts := List.pairwise_cons.mp ordered
    have found : first∈candidate := perm.mem_iff.mp (List.mem_cons_self ..)
    obtain ⟨pre,post,rfl⟩ := List.append_of_mem found
    have moved : (pre++first::post).Perm (first::(pre++post)) := List.perm_middle
    have restPerm : rest.Perm (pre++post) := (perm.trans moved).cons_inv
    have bestTail := ih (pre++post) parts.2 restPerm
    apply Nat.le_trans (prepend_mono first bestTail)
    apply move_to_front
    intro d member
    apply parts.1
    exact restPerm.mem_iff.mpr (List.mem_append.mpr (Or.inl member))

theorem minimum (digits candidate : List Digit) (perm : digits.Perm candidate) :
    value (sort digits)≤value candidate :=
  optimal_of_sorted _ _ (sorted digits) ((permutation digits).trans perm)

end NPFormal.RadixOrder
