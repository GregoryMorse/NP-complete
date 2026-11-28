import NPFormal.CountCubes
namespace NPFormal.CNFDensity
open GadgetSubstitution CountCubes

def pins {n : Nat} (row : List (Signed (Fin n))) (a : Fin n → Bool) (i : Fin n) : Option Bool :=
  if i ∈ row.map Signed.var then some (a i) else none

theorem pins_required {n : Nat} (row : List (Signed (Fin n))) (a : Fin n → Bool) :
    required (pins row a) ≤ row.length := by
  let used := (List.finRange n).filter (fun i => decide (i ∈ row.map Signed.var))
  have unique : used.Nodup := (List.nodup_finRange n).filter _
  have bound := unique.length_le_of_subset (l₂ := row.map Signed.var) (by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2)
  have same : required (pins row a) = used.length := by
    apply congrArg List.length
    apply List.filter_congr
    intro i _
    by_cases hi : i ∈ row.map Signed.var <;> simp [pins,hi]
  rw [same]
  simpa using bound

theorem agrees_row {n : Nat} (row : List (Signed (Fin n))) (a b : Fin n → Bool)
    (h : agrees (pins row a) b = true) :
    rowTruth .cnf (row.map (fun l => l.eval b)) = rowTruth .cnf (row.map (fun l => l.eval a)) := by
  apply congrArg (rowTruth .cnf)
  apply List.map_congr_left
  intro l hl
  have member : l.var ∈ row.map Signed.var := List.mem_map.mpr ⟨l,hl,rfl⟩
  have ha := List.all_eq_true.mp h l.var (List.mem_finRange _)
  have same : b l.var = a l.var := by simpa [pins,member,matchBit] using ha
  simp [Signed.eval,same]

/-- Any nonconstant width-k CNF rejects an entire subcube of dimension n-k.
This is an arbitrary-variable, arbitrary-clause-count theorem. -/
theorem gap (n k : Nat) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length ≤ k) :
    count (evaluate .cnf rows) = 2^n ∨
      count (evaluate .cnf rows) + 2^(n-k) ≤ 2^n := by
  classical
  by_cases full : count (evaluate .cnf rows) = 2^n
  · exact Or.inl full
  · right
    have rejected : ∃ a, evaluate .cnf rows a = false := by
      apply Classical.byContradiction
      intro no
      have all : ∀ a, evaluate .cnf rows a = true := by
        intro a
        cases h : evaluate .cnf rows a with
        | false => exact False.elim (no ⟨a,h⟩)
        | true => rfl
      have eq : count (evaluate .cnf rows) = 2^n := by
        unfold count
        rw [List.filter_eq_self.mpr (fun a _ => all a),CanonicalColumns.columns_length]
      exact full eq
    obtain ⟨a,ha⟩ := rejected
    obtain ⟨row,hr,hfalse⟩ := List.all_eq_false.mp ha
    have cubeRejected : ∀ b, agrees (pins row a) b = true → !evaluate .cnf rows b = true := by
      intro b hb
      have same := agrees_row row a b hb
      have bad : rowTruth .cnf (row.map (fun l => l.eval b)) = false := by
        rw [same]; simpa using hfalse
      have allFalse : evaluate .cnf rows b = false := List.all_eq_false.mpr ⟨row,hr,by simp [bad]⟩
      simp [allFalse]
    have lower := count_mono (agrees (pins row a)) (fun b => !evaluate .cnf rows b) cubeRejected
    rw [count_agrees] at lower
    have cubeWidth := pins_required row a
    have partition := free_required (pins row a)
    have short := width row hr
    have exponent : n-k ≤ free (pins row a) := by omega
    have power := Nat.pow_le_pow_right (by decide : 1 ≤ 2) exponent
    have complement := count_complement (evaluate .cnf rows)
    omega

/-- Exact unrestricted witness recoding of an isolated OR5 needs six variables. -/
theorem or5_variables (n : Nat) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows) = 31) : 6 ≤ n := by
  apply Nat.le_of_not_gt
  intro no
  have small : n ≤ 5 := by omega
  by_cases smaller : n ≤ 4
  · have bound := count_le (evaluate .cnf rows)
    have cap : 2^n ≤ 16 := Nat.pow_le_pow_right (by decide) smaller
    omega
  · have eq : n = 5 := by omega
    subst n
    have density := gap 5 3 rows width
    rw [models] at density
    change 31 = 32 ∨ 31+4 ≤ 32 at density
    omega

/-- The bound covers every positive integer multiplicity greater than one. -/
theorem or5_strict_variables (n q : Nat) (strict : 1 < q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows) = 31*q) : 7 ≤ n := by
  apply Nat.le_of_not_gt
  intro no
  have small : n ≤ 6 := by omega
  by_cases smaller : n ≤ 5
  · have bound := count_le (evaluate .cnf rows)
    have cap : 2^n ≤ 32 := Nat.pow_le_pow_right (by decide) smaller
    omega
  · have eq : n = 6 := by omega
    subst n
    have density := gap 6 3 rows width
    rw [models] at density
    change 31*q = 64 ∨ 31*q+8 ≤ 64 at density
    omega


theorem or4_variables (n : Nat) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows) = 15) : 5 ≤ n := by
  apply Nat.le_of_not_gt
  intro no
  by_cases smaller : n ≤ 3
  · have bound := count_le (evaluate .cnf rows)
    have cap : 2^n ≤ 8 := Nat.pow_le_pow_right (by decide) smaller
    omega
  · have eq : n = 4 := by omega
    subst n
    have density := gap 4 3 rows width
    rw [models] at density
    change 15 = 16 ∨ 15+2 ≤ 16 at density
    omega

theorem or4_strict_variables (n q : Nat) (strict : 1 < q) (rows : Formula (Fin n))
    (width : ∀ row ∈ rows, row.length ≤ 3)
    (models : count (evaluate .cnf rows) = 15*q) : 6 ≤ n := by
  apply Nat.le_of_not_gt
  intro no
  by_cases smaller : n ≤ 4
  · have bound := count_le (evaluate .cnf rows)
    have cap : 2^n ≤ 16 := Nat.pow_le_pow_right (by decide) smaller
    omega
  · have eq : n = 5 := by omega
    subst n
    have density := gap 5 3 rows width
    rw [models] at density
    change 15*q = 32 ∨ 15*q+4 ≤ 32 at density
    omega

end NPFormal.CNFDensity
