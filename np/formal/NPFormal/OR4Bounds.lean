import NPFormal.WidthObstruction
namespace NPFormal.OR4Bounds
open GadgetSubstitution

/-- Finite helper fibers retain all declared, including unused, private bits. -/
def count (h : Nat) (rows : Formula (Sum (Fin 4) (Fin h))) (a : Fin 4 → Bool) : Nat :=
  ((CanonicalColumns.columns h).values.filter (fun y => evaluate .cnf rows (Sum.elim a y))).length

def source (a : Fin 4 → Bool) : Bool := (List.finRange 4).any a

def Uniform (h q : Nat) (rows : Formula (Sum (Fin 4) (Fin h))) : Prop :=
  (∀ row ∈ rows, row.length ≤ 3) ∧ ∀ a, count h rows a = if source a then q else 0

def literal (h : Nat) (i : Fin (4+h)) (sign : Bool) : Signed (Sum (Fin 4) (Fin h)) :=
  ⟨if hi : i.val < 4 then .inl ⟨i.val,hi⟩ else .inr ⟨i.val-4,by have bound := i.isLt; omega⟩,sign⟩

def exactRows : Formula (Sum (Fin 4) (Fin 1)) := [
  [literal 1 0 true,literal 1 1 true,literal 1 4 false],
  [literal 1 0 false,literal 1 4 true],
  [literal 1 1 false,literal 1 4 true],
  [literal 1 4 true,literal 1 2 true,literal 1 3 true]]

def strictRows : Formula (Sum (Fin 4) (Fin 2)) := [
  [literal 2 0 true,literal 2 1 true,literal 2 4 false],
  [literal 2 0 false,literal 2 4 true],
  [literal 2 1 false,literal 2 4 true],
  [literal 2 4 true,literal 2 2 true,literal 2 3 true]]

def decisionRows : Formula (Sum (Fin 4) (Fin 1)) := [
  [literal 1 0 true,literal 1 1 true,literal 1 4 false],
  [literal 1 4 true,literal 1 2 true,literal 1 3 true]]

theorem exact_checked : (CanonicalColumns.columns 4).values.all (fun a =>
    decide (count 1 exactRows a = if source a then 1 else 0)) = true := by decide +kernel

theorem strict_checked : (CanonicalColumns.columns 4).values.all (fun a =>
    decide (count 2 strictRows a = if source a then 2 else 0)) = true := by decide +kernel

theorem exact_uniform : Uniform 1 1 exactRows := by
  refine ⟨by decide,?_⟩
  intro a
  exact of_decide_eq_true (List.all_eq_true.mp exact_checked a ((CanonicalColumns.columns 4).complete a))

theorem strict_uniform : Uniform 2 2 strictRows := by
  refine ⟨by decide,?_⟩
  intro a
  exact of_decide_eq_true (List.all_eq_true.mp strict_checked a ((CanonicalColumns.columns 4).complete a))

theorem zero_rejected (h q : Nat) (rows : Formula (Sum (Fin 4) (Fin h)))
    (valid : Uniform h q rows) : evaluate .cnf rows (fun _ => false) = false := by
  have emptyCount : count h rows (fun _ => false) = 0 := by simpa [source] using valid.2 (fun _ => false)
  have empty : (CanonicalColumns.columns h).values.filter (fun y => evaluate .cnf rows (Sum.elim (fun _ => false) y)) = [] :=
    List.length_eq_zero_iff.mp emptyCount
  have same : (Sum.elim (fun _ : Fin 4 => false) (fun _ : Fin h => false) : Sum (Fin 4) (Fin h) → Bool) = (fun _ => false) := by
    funext v; cases v <;> rfl
  cases hv : evaluate .cnf rows (fun _ => false) with
  | false => rfl
  | true =>
    have mem : (fun _ : Fin h => false) ∈ (CanonicalColumns.columns h).values.filter
        (fun y => evaluate .cnf rows (Sum.elim (fun _ => false) y)) := List.mem_filter.mpr ⟨(CanonicalColumns.columns h).complete (fun _ => false),by rw [same]; exact hv⟩
    rw [empty] at mem
    simp at mem

theorem source_hot (j : Fin 4) : source (fun i => i == j) = true :=
  List.any_eq_true.mpr ⟨j,List.mem_finRange j,by simp⟩

theorem minimum_helpers (h q : Nat) (rows : Formula (Sum (Fin 4) (Fin h)))
    (positive : 0 < q) (valid : Uniform h q rows) : 1 ≤ h := by
  apply WidthObstruction.positive_helpers 4 h 3 (by decide) rows valid.1 (zero_rejected h q rows valid)
  intro j
  have hc : count h rows (fun i => i == j) = q := by simpa [source_hot] using valid.2 (fun i => i == j)
  change 0 < count h rows (fun i => i == j)
  rw [hc]
  exact positive

theorem minimum_strict_helpers (h q : Nat) (rows : Formula (Sum (Fin 4) (Fin h)))
    (strict : 1 < q) (valid : Uniform h q rows) : 2 ≤ h := by
  apply WidthObstruction.strict_division_helpers 4 h 3 q (by decide) strict rows valid.1 (zero_rejected h q rows valid)
  intro j
  change count h rows (fun i => i == j) = q
  simpa [source_hot] using valid.2 (fun i => i == j)

theorem parameters : exactRows.length = 4 ∧ (exactRows.map List.length).sum = 10 ∧
    strictRows.length = 4 ∧ (strictRows.map List.length).sum = 10 := by decide

theorem decision_nonuniform : count 1 decisionRows (fun i => (1 : Nat).testBit i.val) = 1 ∧
    count 1 decisionRows (fun i => (5 : Nat).testBit i.val) = 2 := by decide

end NPFormal.OR4Bounds
