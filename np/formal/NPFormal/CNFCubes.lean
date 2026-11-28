import NPFormal.SupportCompression
set_option linter.unusedSimpArgs false
namespace NPFormal.CNFCubes
open GadgetSubstitution CountCubes

def clause {V : Type} (row : List (Signed V)) (a : V → Bool) : Bool :=
  rowTruth .cnf (row.map (fun l => l.eval a))

/-- Syntactic support, including repeated or contradictory literals. -/
def mask {n : Nat} (row : List (Signed (Fin n))) : Fin n → Option Bool :=
  CNFDensity.pins row (fun _ => false)

abbrev support {n : Nat} (row : List (Signed (Fin n))) := required (mask row)

theorem required_independent {n : Nat} (row : List (Signed (Fin n))) (a : Fin n → Bool) :
    required (CNFDensity.pins row a) = support row := by
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  by_cases h : i ∈ row.map Signed.var <;> simp [CNFDensity.pins,mask,h]

theorem support_le {n : Nat} (row : List (Signed (Fin n))) : support row ≤ row.length :=
  CNFDensity.pins_required row (fun _ => false)

theorem support_le_domain {n : Nat} (row : List (Signed (Fin n))) : support row ≤ n := by
  have h := free_required (mask row)
  change free (mask row) + support row = n at h
  omega

/-- Two falsifying assignments agree at every variable occurring in a clause. -/
theorem falsifiers_agree {n : Nat} (row : List (Signed (Fin n))) (a b : Fin n → Bool)
    (ha : clause row a = false) (hb : clause row b = false) :
    agrees (CNFDensity.pins row a) b = true := by
  apply List.all_eq_true.mpr
  intro i _
  by_cases hi : i ∈ row.map Signed.var
  · obtain ⟨l,hl,he⟩ := List.mem_map.mp hi
    have af : l.eval a = false := by
      have h := List.any_eq_false.mp ha (l.eval a) (List.mem_map.mpr ⟨l,hl,rfl⟩)
      simpa using h
    have bf : l.eval b = false := by
      have h := List.any_eq_false.mp hb (l.eval b) (List.mem_map.mpr ⟨l,hl,rfl⟩)
      simpa using h
    have same : b i = a i := by
      rw [← he]
      cases l with
      | mk v sign => cases sign <;> simp [Signed.eval] at af bf <;> simp_all
    simp [CNFDensity.pins,hi,matchBit,same]
  · simp [CNFDensity.pins,hi,matchBit]

theorem falsifier_cube {n : Nat} (row : List (Signed (Fin n))) (a : Fin n → Bool)
    (ha : clause row a = false) :
    (fun b => !clause row b) = agrees (CNFDensity.pins row a) := by
  funext b
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    exact falsifiers_agree row a b ha (by simpa using h)
  · intro h
    have eq := CNFDensity.agrees_row row a b h
    change clause row b = clause row a at eq
    simp [eq,ha]

/-- A clause rejects zero assignments (a tautology), or one subcube.
    No normal-form assumption or supplied truth table is needed. -/
theorem rejected_count {n : Nat} (row : List (Signed (Fin n))) :
    count (fun a => !clause row a) = 0 ∨
      count (fun a => !clause row a) = 2^(n-support row) := by
  classical
  by_cases h : ∃ a, clause row a = false
  · obtain ⟨a,ha⟩ := h
    right
    rw [falsifier_cube row a ha,count_agrees]
    have partition := free_required (CNFDensity.pins row a)
    rw [required_independent] at partition
    congr 1
    omega
  · left
    have full : (fun a => !clause row a) = (fun _ => false) := by
      funext a
      cases ha : clause row a
      · exact False.elim (h ⟨a,ha⟩)
      · rfl
    rw [full,count_false]

theorem support_append {n : Nat} (left right : List (Signed (Fin n))) :
    support left ≤ support (left++right) ∧ support right ≤ support (left++right) ∧
      support (left++right) ≤ support left + support right := by
  have aux (p q : Fin n → Bool) (xs : List (Fin n)) :
      (xs.filter p).length ≤ (xs.filter (fun i => p i || q i)).length ∧
      (xs.filter q).length ≤ (xs.filter (fun i => p i || q i)).length ∧
      (xs.filter (fun i => p i || q i)).length ≤ (xs.filter p).length + (xs.filter q).length := by
    induction xs with
    | nil => simp
    | cons i xs ih =>
      cases hp : p i <;> cases hq : q i <;> simp [hp,hq] at * <;> omega
  have same : (fun i => (mask (left++right) i).isSome) =
      (fun i => (mask left i).isSome || (mask right i).isSome) := by
    funext i
    by_cases hl : i ∈ left.map Signed.var <;> by_cases hr : i ∈ right.map Signed.var <;>
      simp only [mask,CNFDensity.pins,List.map_append,List.mem_append,hl,hr] <;> decide
  unfold support required
  rw [same]
  exact aux _ _ (List.finRange n)

theorem clause_append {n : Nat} (left right : List (Signed (Fin n))) (a : Fin n → Bool) :
    clause (left++right) a = (clause left a || clause right a) := by
  simp [clause,rowTruth]

theorem inclusion_two_list {A : Type} (xs : List A) (p q : A → Bool) :
    (xs.filter (fun a => !p a && !q a)).length + (xs.filter p).length +
      (xs.filter q).length = xs.length + (xs.filter (fun a => p a && q a)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp,hq] at * <;> omega

theorem pair_count {n : Nat} (left right : List (Signed (Fin n))) :
    count (evaluate .cnf [left,right]) + count (fun a => !clause left a) +
      count (fun a => !clause right a) =
      2^n + count (fun a => !clause (left++right) a) := by
  have h := inclusion_two_list (CanonicalColumns.columns n).values
    (fun a => !clause left a) (fun a => !clause right a)
  have ev : evaluate .cnf [left,right] = (fun a => clause left a && clause right a) := by
    funext a
    simp [evaluate,clause]
  simpa only [count,ev,clause_append,CanonicalColumns.columns_length,
    Bool.not_or,Bool.not_not] using h

theorem no_empty_clause {n : Nat} (rows : Formula (Fin n))
    (positive : 0 < count (evaluate .cnf rows)) : [] ∉ rows := by
  intro h
  have empty : evaluate .cnf rows = (fun _ => false) := by
    funext a
    exact List.all_eq_false.mpr ⟨[],h,by simp [rowTruth]⟩
  rw [empty,count_false] at positive
  omega

theorem literals_lower {V : Type} {k : Nat} (rows : Formula V)
    (minimum : ∀ row ∈ rows, k ≤ row.length) : k*rows.length ≤ (rows.map List.length).sum := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have head := minimum row (by simp)
    have tail := ih (fun r hr => minimum r (by simp [hr]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

/-- Equality in an additive row-size lower bound forces every row to be tight. -/
theorem literals_tight {V : Type} {k : Nat} (rows : Formula V)
    (minimum : ∀ row ∈ rows, k≤row.length)
    (total : (rows.map List.length).sum=k*rows.length) : ∀ row ∈ rows, row.length=k := by
  induction rows with
  | nil => simp
  | cons head tail ih =>
    have first := minimum head (by simp)
    have rest : ∀ row ∈ tail, k≤row.length := fun row hr => minimum row (by simp [hr])
    have lower := literals_lower tail rest
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ] at total
    have tight : head.length=k := by omega
    have tailTotal : (tail.map List.length).sum=k*tail.length := by omega
    intro row hr
    rcases List.mem_cons.mp hr with rfl | hr
    · exact tight
    · exact ih rest tailTotal row hr

end NPFormal.CNFCubes
