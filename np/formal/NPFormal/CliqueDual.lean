import NPFormal.SharedRanks

set_option autoImplicit false
set_option warningAsError true

/-! A dual bound for the graph partition used by the rank proof.
The measured weights, and the bound on each clique, are inputs. -/
namespace NPFormal.CliqueDual

variable {V : Type} (w : V → Nat) (clique : List V → Prop)

private theorem permSum {xs ys : List Nat} (perm : xs.Perm ys) : xs.sum = ys.sum := by
  induction perm with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap a b tail => simp only [List.sum_cons] <;> omega
  | trans _ _ left right => exact left.trans right

/-- Distribute the total weight over the groups in a partition. -/
theorem sumBound (cap : Nat)
    (bound : ∀ c, clique c → (c.map w).sum ≤ cap)
    (groups : List (List V)) (valid : ∀ c ∈ groups, clique c) :
    (groups.flatten.map w).sum ≤ groups.length * cap := by
  induction groups with
  | nil => simp
  | cons c tail ih =>
    have head := bound c (valid c (by simp))
    have rest := ih (fun d hd => valid d (by simp [hd]))
    simp only [List.flatten_cons, List.map_append, List.sum_append,
      List.length_cons, Nat.succ_mul]
    omega

/-- A nonnegative integer weighting certified on the cliques rules out
every partition into strictly fewer than k groups. -/
theorem noDeficit (cap k : Nat) (vertices : List V)
    (bound : ∀ c, clique c → (c.map w).sum ≤ cap)
    (heavy : (k-1)*cap < (vertices.map w).sum)
    (groups : List (List V)) (partition : groups.flatten.Perm vertices)
    (valid : ∀ c ∈ groups, clique c) : k ≤ groups.length := by
  have total := sumBound w clique cap bound groups valid
  rw [permSum (partition.map w)] at total
  apply Nat.le_of_not_gt
  intro few
  have small : groups.length ≤ k - 1 := by omega
  exact Nat.not_lt_of_ge (Nat.le_trans total (Nat.mul_le_mul_right cap small)) heavy

-- Arithmetic in the three distinct graph certificates of study 38.
example : (69-1)*100002 < 6874997 := by decide +kernel
example : (58-1)*100000 < 5773328 := by decide +kernel
example : (64-1)*100001 < 6366670 := by decide +kernel

end NPFormal.CliqueDual
