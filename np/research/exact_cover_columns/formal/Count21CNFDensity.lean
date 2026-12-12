import Count21CNFBounds

namespace NPFormal.Count21CNFDensity

open GadgetSubstitution CountCubes CNFCubes Count21CNFBounds

private theorem count_eq_of_imp {n : Nat} {p q : (Fin n → Bool) → Bool}
    (imp : ∀ a, p a = true → q a = true) (equal : count p = count q) : p = q := by
  have partition (xs : List (Fin n → Bool)) :
      (xs.filter p).length + (xs.filter (fun a => q a && !p a)).length = (xs.filter q).length := by
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases hp : p a
      · cases hq : q a <;> simp [hp, hq] <;> omega
      · have hq := imp a hp
        simp [hp, hq]
        omega
  have census := partition (CanonicalColumns.columns n).values
  change count p + count (fun a => q a && !p a) = count q at census
  have zero : count (fun a => q a && !p a) = 0 := by omega
  funext a
  cases hp : p a
  · cases hq : q a
    · rfl
    · have h : a ∈ (CanonicalColumns.columns n).values.filter (fun a => q a && !p a) := List.mem_filter.mpr ⟨(CanonicalColumns.columns n).complete a,
        show (fun a => q a && !p a) a = true by simp [hp, hq]⟩
      have length := List.length_pos_of_mem h
      change 0 < count (fun a => q a && !p a) at length
      omega
  · exact (imp a hp).symm

private theorem rejected_zero {n : Nat} (row : List (Signed (Fin n)))
    (zero : count (fun a => !clause row a) = 0) : ∀ a, clause row a = true := by
  have equality : (fun _ : Fin n → Bool => false) = (fun a => !clause row a) :=
    count_eq_of_imp (fun _ h => by contradiction) (by simpa only [count_false] using zero.symm)
  intro a
  simpa using (congrFun equality a).symm

private theorem satisfied_row {n : Nat} {rows : Formula (Fin n)} {a : Fin n → Bool}
    (sat : evaluate .cnf rows a = true) (row : List (Signed (Fin n))) (member : row ∈ rows) :
    clause row a = true := List.all_eq_true.mp sat row member

private theorem one_cut {rows : Formula (Fin 5)} (models : count (evaluate .cnf rows) = 21)
    {row : List (Signed (Fin 5))} (member : row ∈ rows) (width : row.length ≤ 2) :
    count (fun a => !clause row a) = 0 ∨ count (fun a => !clause row a) = 8 := by
  have cap := count_mono (evaluate .cnf rows) (clause row) (fun _ sat => satisfied_row sat row member)
  have total := count_complement (clause row)
  rcases rejected_count row with none | fixed
  · exact Or.inl none
  · have support_bound := Nat.le_trans (support_le row) width
    have support_two : support row = 2 := by
      apply Classical.byContradiction
      intro not_two
      have power : 2 ^ 4 ≤ 2 ^ (5 - support row) := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    exact Or.inr (by simpa [support_two] using fixed)

private theorem pair_cuts {rows : Formula (Fin 5)} (models : count (evaluate .cnf rows) = 21)
    {left right : List (Signed (Fin 5))} (left_mem : left ∈ rows) (right_mem : right ∈ rows)
    (left_cut : count (fun a => !clause left a) = 8)
    (right_cut : count (fun a => !clause right a) = 8) : clause left = clause right := by
  have bound := count_mono (evaluate .cnf rows) (evaluate .cnf [left, right]) (fun a sat => by
    apply List.all_eq_true.mpr
    intro row member
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
    rcases member with same | same
    · subst row
      exact satisfied_row sat left left_mem
    · subst row
      exact satisfied_row sat right right_mem)
  have inclusion := pair_count left right
  let intersection := fun a => !clause (left ++ right) a
  have left_imp : ∀ a, intersection a = true → (!clause left a) = true := by
    intro a h
    have both : !clause left a && !clause right a = true := by
      simpa [intersection, clause_append, Bool.not_or] using h
    cases hl : clause left a <;> cases hr : clause right a <;>
      simp [hl, hr] at both ⊢
  have right_imp : ∀ a, intersection a = true → (!clause right a) = true := by
    intro a h
    have both : !clause left a && !clause right a = true := by
      simpa [intersection, clause_append, Bool.not_or] using h
    cases hl : clause left a <;> cases hr : clause right a <;>
      simp [hl, hr] at both ⊢
  have cap := count_mono intersection (fun a => !clause left a) left_imp
  change count (evaluate .cnf [left,right]) + count (fun a => !clause left a) +
    count (fun a => !clause right a) = 2^5 + count intersection at inclusion
  have fixed : count intersection = 8 := by
    rcases rejected_count (left ++ right) with none | fixed
    · change count intersection = 0 at none
      omega
    · change count intersection = 2^(5-support (left ++ right)) at fixed
      have exp : 3 ≤ 5 - support (left ++ right) := by
        apply Classical.byContradiction
        intro small
        have upper : 2^(5-support (left ++ right)) ≤ 2^2 :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have lower : 2^3 ≤ 2^(5-support (left ++ right)) := Nat.pow_le_pow_right (by decide) exp
      omega
  have eq_left := count_eq_of_imp left_imp (fixed.trans left_cut.symm)
  have eq_right := count_eq_of_imp right_imp (fixed.trans right_cut.symm)
  funext a
  have eq := congrFun (eq_left.symm.trans eq_right) a
  simpa using eq

/-- In five variables, a 2-CNF with at least 21 models has either 24 or 32 models.
    The proof only needs to exclude 21 and applies to arbitrarily many raw rows. -/
theorem five_binary_excludes (rows : Formula (Fin 5))
    (width : ∀ row ∈ rows, row.length ≤ 2) : count (evaluate .cnf rows) ≠ 21 := by
  classical
  intro models
  have cuts : ∀ row ∈ rows, count (fun a => !clause row a) = 0 ∨
      count (fun a => !clause row a) = 8 := fun row member => one_cut models member (width row member)
  by_cases pivot : ∃ row ∈ rows, count (fun a => !clause row a) = 8
  · obtain ⟨pivot, member, eight⟩ := pivot
    have semantics : evaluate .cnf rows = clause pivot := by
      funext a
      apply Bool.eq_iff_iff.mpr
      refine ⟨fun sat => satisfied_row sat pivot member, fun good => ?_⟩
      apply List.all_eq_true.mpr
      intro row here
      change clause row a = true
      rcases cuts row here with zero | positive
      · exact rejected_zero row zero a
      · rw [pair_cuts models here member positive eight]
        exact good
    have complement := count_complement (clause pivot)
    rw [semantics] at models
    omega
  · have semantics : evaluate .cnf rows = evaluate .cnf ([] : Formula (Fin 5)) := by
      funext a
      change evaluate .cnf rows a = true
      apply List.all_eq_true.mpr
      intro row here
      change clause row a = true
      rcases cuts row here with zero | positive
      · exact rejected_zero row zero a
      · exact False.elim (pivot ⟨row, here, positive⟩)
    rw [semantics, count_empty] at models
    omega

theorem binary_variables_minimum {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) (width : ∀ row ∈ rows, row.length ≤ 2) :
    6 ≤ n := by
  have minimum := variables_minimum rows h
  obtain ⟨q, positive, models⟩ := (positive_multiple_iff _).mp h
  by_cases strict : 1 < q
  · exact strict_variables_minimum rows strict models
  · apply Classical.byContradiction
    intro small
    have size : n = 5 := by omega
    subst n
    have exactCount : count (evaluate .cnf rows) = 21 := by omega
    exact five_binary_excludes rows width exactCount

end NPFormal.Count21CNFDensity
