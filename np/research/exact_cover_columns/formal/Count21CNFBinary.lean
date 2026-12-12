import Count21CNFBounds

namespace NPFormal.Count21CNFBinary

open GadgetSubstitution CountCubes SupportCompression Count21CNFBounds

/-- Every preserved accepting word of an injection consumes one target model. -/
private theorem count_le_of_injection {n k : Nat} {p : (Fin n → Bool) → Bool}
    {q : (Fin k → Bool) → Bool} (f : (Fin n → Bool) → Fin k → Bool)
    (injective : Function.Injective f) (preserves : ∀ a, p a = true → q (f a) = true) :
    count p ≤ count q := by
  let source := (CanonicalColumns.columns n).values.filter p
  let target := (CanonicalColumns.columns k).values.filter q
  have unique : (source.map f).Nodup := by
    apply List.pairwise_map.mpr
    exact ((CanonicalColumns.columns n).nodup.filter p).imp (fun ne eq => ne (injective eq))
  have subset : source.map f ⊆ target := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact List.mem_filter.mpr ⟨(CanonicalColumns.columns k).complete _, preserves _ (List.mem_filter.mp ha).2⟩
  have bound := unique.length_le_of_subset subset
  simpa only [source, target, List.length_map, count] using bound

def threePairs (w : Fin 6 → Bool) : Bool :=
  (w 0 || w 1) && (w 2 || w 3) && (w 4 || w 5)

theorem three_pairs_count : count threePairs = 27 := by decide +kernel

def compatible (i j : Fin 6) (same : Bool) (w : Fin 6 → Bool) : Bool :=
  w i == (if same then w j else !(w j))

theorem three_pairs_collision :
    ∀ (i j : Fin 6) (same : Bool), i ≠ j →
      count (fun w => threePairs w && compatible i j same w) ≤ 18 := by decide +kernel

def tape {n : Nat} (l : Fin 6 → Signed (Fin n)) : Formula (Fin n) :=
  [[l 0, l 1], [l 2, l 3], [l 4, l 5]]

def readLiterals {n : Nat} (l : Fin 6 → Signed (Fin n)) (a : Fin n → Bool) : Fin 6 → Bool :=
  fun i => (l i).eval a

theorem tape_truth {n : Nat} (l : Fin 6 → Signed (Fin n)) (a : Fin n → Bool) :
    evaluate .cnf (tape l) a = threePairs (readLiterals l a) := by
  simp [tape, threePairs, readLiterals, evaluate, rowTruth, Bool.and_assoc]

private theorem read_injective {n : Nat} (l : Fin 6 → Signed (Fin n))
    (covers : ∀ v, ∃ i, (l i).var = v) : Function.Injective (readLiterals l) := by
  intro a b eq
  funext v
  obtain ⟨i, hi⟩ := covers v
  have at_i := congrFun eq i
  cases hsign : (l i).positive <;> simpa [readLiterals, Signed.eval, hsign, hi] using at_i

private noncomputable def restore {n : Nat} (l : Fin 6 → Signed (Fin n))
    (covers : ∀ v, ∃ i, (l i).var = v) (w : Fin 6 → Bool) (v : Fin n) : Bool :=
  let i := (covers v).choose
  if (l i).positive then w i else !(w i)

private theorem restored {n : Nat} (l : Fin 6 → Signed (Fin n))
    (covers : ∀ v, ∃ i, (l i).var = v) (distinct : Function.Injective (fun i => (l i).var))
    (w : Fin 6 → Bool) : readLiterals l (restore l covers w) = w := by
  funext i
  have hi : (covers (l i).var).choose = i := distinct (covers (l i).var).choose_spec
  simp only [readLiterals, Signed.eval, restore, hi]
  cases (l i).positive <;> simp

theorem tape_count_exclusion {n : Nat} (l : Fin 6 → Signed (Fin n))
    (covers : ∀ v, ∃ i, (l i).var = v) :
    ¬ PositiveMultiple (count (evaluate .cnf (tape l))) := by
  classical
  intro h
  have inj := read_injective l covers
  have mapped := count_le_of_injection (p := evaluate .cnf (tape l)) (readLiterals l) inj (q := threePairs)
    (fun a ha => (tape_truth l a) ▸ ha)
  by_cases distinct : Function.Injective (fun i => (l i).var)
  · have inverse := restored l covers distinct
    have same := count_le_of_injection (restore l covers)
      (p := threePairs) (q := evaluate .cnf (tape l))
      (fun a b eq => by rw [← inverse a, ← inverse b, eq])
      (fun w hw => by rw [tape_truth, inverse]; exact hw)
    have eq : count (evaluate .cnf (tape l)) = 27 :=
      (Nat.le_antisymm mapped same).trans three_pairs_count
    exact (by decide : ¬ 21 ∣ 27) (eq ▸ h.2)
  · have existsPair : ∃ i j, (l i).var = (l j).var ∧ i ≠ j := by
      apply Classical.byContradiction
      intro absent
      exact distinct (fun i j eq => Classical.byContradiction (fun ne => absent ⟨i, j, eq, ne⟩))
    obtain ⟨i, j, sameVar, ne⟩ := existsPair
    have collision (a : Fin n → Bool) :
        compatible i j ((l i).positive == (l j).positive) (readLiterals l a) = true := by
      simp only [compatible, readLiterals, Signed.eval, sameVar]
      cases (l i).positive <;> cases (l j).positive <;> cases a (l j).var <;> rfl
    have bound := count_le_of_injection (p := evaluate .cnf (tape l)) (readLiterals l) inj
      (q := fun w => threePairs w && compatible i j ((l i).positive == (l j).positive) w)
      (fun a ha => by simp only [← tape_truth, ha, collision, Bool.and_self])
    have cap := Nat.le_trans bound (three_pairs_collision i j _ ne)
    obtain ⟨q, positive, eq⟩ := (positive_multiple_iff _).mp h
    omega

theorem strip_units {n k : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) (width : ∀ row ∈ rows, row.length ≤ k) :
    ∃ residual : Formula (Fin n), PositiveMultiple (count (evaluate .cnf residual)) ∧
      (residual.map List.length).sum ≤ (rows.map List.length).sum ∧
      ∀ row ∈ residual, 2 ≤ row.length ∧ row.length ≤ k := by
  classical
  by_cases unit : ∃ lit, [lit] ∈ rows
  · obtain ⟨lit, member⟩ := unit
    let residual := UnitElimination.residual lit.var lit.positive rows
    have smaller : (residual.map List.length).sum + 1 ≤ (rows.map List.length).sum :=
      UnitElimination.literals_decrease lit rows member
    have positive : PositiveMultiple (count (evaluate .cnf residual)) := by
      rw [UnitElimination.count_factor lit rows member]
      obtain ⟨q, positive, eq⟩ := (positive_multiple_iff _).mp h
      exact (positive_multiple_iff _).mpr ⟨q * 2, by omega, by rw [eq, Nat.mul_assoc]⟩
    obtain ⟨trimmed, count_trimmed, length_trimmed, clauses⟩ :=
      strip_units residual positive (UnitElimination.width lit.var lit.positive rows width)
    exact ⟨trimmed, count_trimmed, by omega, clauses⟩
  · refine ⟨rows, h, Nat.le_refl _, fun row member => ⟨?_, width _ member⟩⟩
    cases row with
    | nil => exact False.elim (CNFCubes.no_empty_clause rows h.1 member)
    | cons l rest =>
      cases rest with
      | nil => exact False.elim (unit ⟨l, member⟩)
      | cons l' rest => simp
termination_by (rows.map List.length).sum
decreasing_by exact Nat.lt_of_succ_le smaller

theorem width_minimum {n k : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) (width : ∀ row ∈ rows, row.length ≤ k) : 2 ≤ k := by
  obtain ⟨residual, count_residual, _, bound⟩ := strip_units rows h width
  have nonempty := rows_nonempty residual count_residual
  cases residual with
  | nil => simp at nonempty
  | cons row rest =>
    have b := bound row (by simp)
    omega

private theorem two_literals {V : Type} (row : List (Signed V)) (h : row.length = 2) :
    ∃ a b, row = [a, b] := by
  cases row with
  | nil => simp at h
  | cons a rest =>
    cases rest with
    | nil => simp at h
    | cons b tail =>
      have empty : tail = [] := by simpa using h
      exact ⟨a, b, by rw [empty]⟩

private theorem tape_shape {n : Nat} (rows : Formula (Fin n)) (m : rows.length = 3)
    (shape : ∀ row ∈ rows, row.length = 2) : ∃ l : Fin 6 → Signed (Fin n), rows = tape l := by
  cases rows with
  | nil => simp at m
  | cons row₁ rest =>
    cases rest with
    | nil => simp at m
    | cons row₂ rest =>
      cases rest with
      | nil => simp at m
      | cons row₃ rest =>
        have empty : rest = [] := by simpa using m
        subst rest
        obtain ⟨a, b, rfl⟩ := two_literals row₁ (shape _ (by simp))
        obtain ⟨c, d, rfl⟩ := two_literals row₂ (shape _ (by simp))
        obtain ⟨e, f, rfl⟩ := two_literals row₃ (shape _ (by simp))
        exact ⟨fun i => [a,b,c,d,e,f].get ⟨i.val, i.isLt⟩, rfl⟩

private theorem tape_covers {n : Nat} (l : Fin 6 → Signed (Fin n))
    (all : ∀ v, occurs (tape l) v = true) : ∀ v, ∃ i, (l i).var = v := by
  intro v
  have member : v ∈ variables (tape l) := of_decide_eq_true (all v)
  simp [variables, tape] at member
  rcases member with h | h | h | h | h | h
  · exact ⟨0, h.symm⟩
  · exact ⟨1, h.symm⟩
  · exact ⟨2, h.symm⟩
  · exact ⟨3, h.symm⟩
  · exact ⟨4, h.symm⟩
  · exact ⟨5, h.symm⟩

theorem literals_minimum {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) (width : ∀ row ∈ rows, row.length ≤ 2) :
    8 ≤ (rows.map List.length).sum := by
  apply Classical.byContradiction
  intro small
  obtain ⟨stripped, models, reduced, lengths⟩ := strip_units rows h width
  let compact := compress (occurs stripped) (occurs_nonempty stripped models) stripped
  have positive := compressed_multiple stripped models
  have covered := compressed_covers stripped (occurs_nonempty stripped models)
  have sizeEq : compact.map List.length = stripped.map List.length := by
    exact (substitution_sizes (rename (occurs stripped) (occurs_nonempty stripped models)) stripped).2
  have rowLength : ∀ row ∈ compact, row.length = 2 := by
    intro row member
    have hm : row.length ∈ compact.map List.length := List.mem_map_of_mem member
    rw [sizeEq] at hm
    obtain ⟨prior, inside, same⟩ := List.mem_map.mp hm
    have h := lengths prior inside
    omega
  have literalCap : (compact.map List.length).sum < 8 := by rw [sizeEq]; omega
  have literalMin := Count21CNFBounds.literals_minimum compact positive
  have lower := CNFCubes.literals_lower compact (k := 2) (fun r hr => by simp [rowLength r hr])
  have upper := SupportCompression.literals_le_width compact (k := 2) (fun r hr => by simp [rowLength r hr])
  obtain ⟨l, eq⟩ := tape_shape compact (by omega) rowLength
  have h' : PositiveMultiple (count (evaluate .cnf compact)) := positive
  have c' : ∀ v, occurs compact v = true := covered
  rw [eq] at h' c'
  exact tape_count_exclusion l (tape_covers l c') h'

theorem clauses_minimum {n : Nat} (rows : Formula (Fin n))
    (h : PositiveMultiple (count (evaluate .cnf rows))) (width : ∀ row ∈ rows, row.length ≤ 2) :
    4 ≤ rows.length := by
  have bound := literals_minimum rows h width
  have cap := SupportCompression.literals_le_width rows width
  omega

end NPFormal.Count21CNFBinary
