import NPFormal.Prefix

namespace NPFormal

/-- The truth-valued clauses produced at a fixed original/auxiliary
valuation. An incorrect auxiliary-vector shape emits an empty clause. -/
def emitted (xs aux : List Bool) : List (List Bool) :=
  match xs, aux with
  | a :: b :: c :: d :: tail, z :: zs =>
    [a,b,!z] :: [!a,z] :: [!b,z] :: emitted (z :: c :: d :: tail) zs
  | _ :: _ :: _ :: _ :: _, [] => [[]]
  | _, [] => [xs]
  | _, _ :: _ => [[]]
termination_by xs.length
decreasing_by simp_all <;> omega

def holds (clauses : List (List Bool)) : Bool := clauses.all (fun c => c.any id)
def occurrences (clauses : List (List Bool)) : Nat := (clauses.map List.length).sum

theorem emitted_correct (xs aux : List Bool) : holds (emitted xs aux) = true ↔ splitHolds xs aux := by
  have claim : ∀ n, ∀ ys : List Bool, ys.length = n → ∀ zs,
      holds (emitted ys zs) = true ↔ splitHolds ys zs := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen zs
      match ys with
      | [] => cases zs <;> simp [emitted, holds, splitHolds]
      | [a] => cases zs <;> simp [emitted, holds, splitHolds]
      | [a,b] => cases zs <;> simp [emitted, holds, splitHolds]
      | [a,b,c] => cases zs <;> simp [emitted, holds, splitHolds]
      | a :: b :: c :: d :: tail =>
        cases zs with
        | nil => simp [emitted, holds, splitHolds]
        | cons z rest =>
          have hi := ih _ (by simp only [List.length_cons] at hlen ⊢; omega)
            (z :: c :: d :: tail) rfl rest
          dsimp only [holds] at hi
          simp only [emitted, holds, List.all_cons, Bool.and_eq_true, splitHolds, orGate]
          rw [hi]
          simp [Bool.or_assoc, and_assoc]
  exact claim xs.length xs rfl aux

/-- Width and exact clause/literal counts for every source clause. -/
theorem emitted_accounting (xs : List Bool) :
    (∀ c ∈ emitted xs (prefixValues xs), c.length ≤ 3) ∧
    (emitted xs (prefixValues xs)).length = 1 + 3 * (xs.length - 3) ∧
    occurrences (emitted xs (prefixValues xs)) = xs.length + 6 * (xs.length - 3) := by
  have claim : ∀ n, ∀ ys : List Bool, ys.length = n →
      (∀ c ∈ emitted ys (prefixValues ys), c.length ≤ 3) ∧
      (emitted ys (prefixValues ys)).length = 1 + 3 * (ys.length - 3) ∧
      occurrences (emitted ys (prefixValues ys)) = ys.length + 6 * (ys.length - 3) := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen
      match ys with
      | [] => simp [prefixValues, emitted, occurrences]
      | [a] => simp [prefixValues, emitted, occurrences]
      | [a,b] => simp [prefixValues, emitted, occurrences]
      | [a,b,c] => simp [prefixValues, emitted, occurrences]
      | a :: b :: c :: d :: tail =>
        have hi := ih _ (by simp only [List.length_cons] at hlen ⊢; omega)
          ((a || b) :: c :: d :: tail) rfl
        rw [prefixValues, emitted]
        refine ⟨?_, ?_, ?_⟩
        · intro row hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | rfl | rfl | hr
          · simp
          · simp
          · simp
          · exact hi.1 row hr
        · simp only [List.length_cons] at hi ⊢
          omega
        · simp only [occurrences, List.map_cons, List.sum_cons, List.length_cons,
            List.length_nil] at hi ⊢
          omega
  exact claim xs.length xs rfl

end NPFormal
