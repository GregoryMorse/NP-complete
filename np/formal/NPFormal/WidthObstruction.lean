import NPFormal.CanonicalColumns
set_option linter.unusedSimpArgs false
namespace NPFormal.WidthObstruction
open GadgetSubstitution

def hot {n : Nat} {H : Type} (j : Fin n) : Sum (Fin n) H → Bool
  | .inl i => i == j
  | .inr _ => false

/-- A clause rejecting zero but accepted by every one-hot boundary must
mention all boundary ports. Repeated and opposite literals are permitted. -/
theorem essential_clause {n : Nat} {H : Type} (row : List (Signed (Sum (Fin n) H)))
    (zero : rowTruth .cnf (row.map (fun l => l.eval (fun _ => false))) = false)
    (hots : ∀ j : Fin n, rowTruth .cnf (row.map (fun l => l.eval (hot j))) = true) :
    n ≤ row.length := by
  classical
  have allZero : ∀ l ∈ row, l.eval (fun _ => false) = false := by
    simpa [rowTruth,List.any_eq_false] using zero
  have covered : ∀ j : Fin n, (Sum.inl j : Sum (Fin n) H) ∈ row.map Signed.var := by
    intro j
    obtain ⟨l,hl,htrue⟩ := List.any_eq_true.mp (hots j)
    obtain ⟨lit,hmem,rfl⟩ := List.mem_map.mp hl
    have hz := allZero lit hmem
    have hp : lit.positive = true := by
      cases h : lit.positive <;> simp [Signed.eval,h] at hz ⊢
    have hv : hot j lit.var = true := by simpa [Signed.eval,hp] using htrue
    have eq : lit.var = .inl j := by
      cases hi : lit.var with
      | inl i =>
        have h : i = j := by simpa [hot,hi] using hv
        simp [hi,h]
      | inr i => simp [hot,hi] at hv
    exact List.mem_map.mpr ⟨lit,hmem,eq⟩
  let ports : List (Sum (Fin n) H) := (List.finRange n).map Sum.inl
  have unique : ports.Nodup := (List.nodup_finRange n).map _ (fun _ _ h he => h (Sum.inl.inj he))
  have hl := unique.length_le_of_subset (l₂ := row.map Signed.var) (by
    intro v hv
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hv
    exact covered j)
  simpa [ports] using hl

theorem narrow_impossible {n : Nat} {H : Type} (rows : Formula (Sum (Fin n) H))
    (k : Nat) (narrow : k < n) (width : ∀ row ∈ rows, row.length ≤ k)
    (zero : evaluate .cnf rows (fun _ => false) = false)
    (hots : ∀ j : Fin n, evaluate .cnf rows (hot j) = true) : False := by
  obtain ⟨row,hr,hfalse⟩ := List.all_eq_false.mp zero
  have hf : rowTruth .cnf (row.map (fun l => l.eval (fun _ => false))) = false := by simpa using hfalse
  have wide := essential_clause row hf (fun j => List.all_eq_true.mp (hots j) row hr)
  have short := width row hr
  omega

/-- Full-capacity fibers force every helper assignment to survive. Therefore
uniform factor 2^h cannot encode OR(n) below width n, for every helper count. -/
theorem full_capacity_impossible (n h k : Nat) (narrow : k < n)
    (rows : Formula (Sum (Fin n) (Fin h))) (width : ∀ row ∈ rows, row.length ≤ k)
    (zero : evaluate .cnf rows (fun _ => false) = false)
    (capacity : ∀ j : Fin n,
      ((CanonicalColumns.columns h).values.filter (fun y =>
        evaluate .cnf rows (Sum.elim (fun i => i == j) y))).length = 2^h) : False := by
  apply narrow_impossible rows k narrow width zero
  intro j
  have whole : ((CanonicalColumns.columns h).values.filter (fun y =>
      evaluate .cnf rows (Sum.elim (fun i => i == j) y))).length =
      (CanonicalColumns.columns h).values.length := by
    rw [CanonicalColumns.columns_length]
    exact capacity j
  have all := List.length_filter_eq_length_iff.mp whole
  have values : Sum.elim (fun i : Fin n => i == j) (fun _ : Fin h => false) = hot j := by
    funext v; cases v <;> rfl
  rw [← values]
  exact all (fun _ => false) ((CanonicalColumns.columns h).complete _)

theorem positive_helpers (n h k : Nat) (narrow : k < n)
    (rows : Formula (Sum (Fin n) (Fin h))) (width : ∀ row ∈ rows, row.length ≤ k)
    (zero : evaluate .cnf rows (fun _ => false) = false)
    (positive : ∀ j : Fin n, 0 <
      ((CanonicalColumns.columns h).values.filter (fun y =>
        evaluate .cnf rows (Sum.elim (fun i => i == j) y))).length) : 1 ≤ h := by
  cases h with
  | zero =>
    apply False.elim
    apply full_capacity_impossible n 0 k narrow rows width zero
    intro j
    have bound := List.length_filter_le (fun y => evaluate .cnf rows (Sum.elim (fun i => i == j) y))
      (CanonicalColumns.columns 0).values
    rw [CanonicalColumns.columns_length] at bound
    have hp := positive j
    simp only [Nat.pow_zero] at bound ⊢
    omega
  | succ h => omega

theorem strict_division_helpers (n h k q : Nat) (narrow : k < n) (strict : 1 < q)
    (rows : Formula (Sum (Fin n) (Fin h))) (width : ∀ row ∈ rows, row.length ≤ k)
    (zero : evaluate .cnf rows (fun _ => false) = false)
    (counts : ∀ j : Fin n,
      ((CanonicalColumns.columns h).values.filter (fun y =>
        evaluate .cnf rows (Sum.elim (fun i => i == j) y))).length = q) :
    2 ≤ h := by
  have port : 0 < n := by omega
  have bound := List.length_filter_le
    (fun y => evaluate .cnf rows (Sum.elim (fun i => i == (⟨0,port⟩ : Fin n)) y)) (CanonicalColumns.columns h).values
  rw [counts,CanonicalColumns.columns_length] at bound
  cases h with
  | zero => simp at bound; omega
  | succ h =>
    cases h with
    | zero =>
      have eq : q = 2^1 := by simp only [Nat.pow_one] at bound ⊢; omega
      exact False.elim (full_capacity_impossible n 1 k narrow rows width zero (fun j => (counts j).trans eq))
    | succ h => omega

end NPFormal.WidthObstruction
