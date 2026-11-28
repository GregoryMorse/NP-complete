import NPFormal.GadgetSubstitution
set_option linter.unusedSimpArgs false

namespace NPFormal.ClauseCosts
open GadgetSubstitution

def width {A : Type} (rows : List (List A)) : Nat := (rows.map List.length).foldr Nat.max 0

theorem foldr_max (xs : List Nat) (base : Nat) : xs.foldr Nat.max base=Nat.max (xs.foldr Nat.max 0) base := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.max_assoc]

theorem width_append {A : Type} (first second : List (List A)) :
    width (first++second)=Nat.max (width first) (width second) := by
  unfold width
  rw [List.map_append,List.foldr_append]
  exact foldr_max _ _

theorem width_le {A : Type} (rows : List (List A)) (k : Nat) : width rows≤k ↔ ∀ row∈rows,row.length≤k := by
  induction rows with
  | nil => simp [width]
  | cons row rest ih => simp [width,Nat.max_le,← ih]

theorem width_substitute {V W : Type} (rename : V → Signed W) (rows : Formula V) :
    width (GadgetSubstitution.substitute rename rows)=width rows := by
  simp [width,GadgetSubstitution.substitute,List.map_map,Function.comp_def]


/-- One length-based accounting interface covers clause count, occurrences
    and fresh-prefix helper count without repeating allocation proofs. -/
def cost {V : Type} (weight : Nat → Nat) (rows : Formula V) : Nat :=
  (rows.map (fun row => weight row.length)).sum

theorem append {V : Type} (weight : Nat → Nat) (left right : Formula V) :
    cost weight (left++right)=cost weight left+cost weight right := by
  simp only [cost,List.map_append,List.sum_append]

theorem flatMap {A V : Type} (weight : Nat → Nat) (xs : List A) (rows : A → Formula V) :
    cost weight (xs.flatMap rows)=(xs.map (fun a => cost weight (rows a))).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp only [List.flatMap_cons,append,ih,List.map_cons,List.sum_cons]

theorem clauses {V : Type} (rows : Formula V) : cost (fun _ => 1) rows=rows.length := by
  simp only [cost,List.map_const',List.sum_replicate_nat,Nat.mul_one]

theorem substitute {V W : Type} (weight : Nat → Nat) (rename : V → Signed W) (rows : Formula V) :
    cost weight (GadgetSubstitution.substitute rename rows)=cost weight rows := by
  simp only [cost,GadgetSubstitution.substitute,List.map_map,Function.comp_def,List.length_map]

theorem zero_iff {V : Type} (weight : Nat → Nat) (rows : Formula V) :
    cost weight rows=0 ↔ ∀ row ∈ rows, weight row.length=0 := by
  induction rows with
  | nil => simp [cost]
  | cons row rest ih => simp only [cost,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff,
      List.mem_cons,forall_eq_or_imp] at ih ⊢; exact and_congr Iff.rfl ih

theorem occurrence_upper {V : Type} (rows : Formula V) (width : Nat)
    (bounded : ∀ row ∈ rows, row.length ≤ width) :
    (rows.map List.length).sum ≤ width*rows.length := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have first := bounded row (by simp)
    have tail := ih (fun c hc => bounded c (by simp [hc]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem width_three_of_cost {V : Type} (rows : Formula V) (bounded : ∀ row∈rows,row.length≤3)
    (expensive : 2*rows.length<(rows.map List.length).sum) : width rows=3 := by
  have upper := (width_le rows 3).mpr bounded
  have lower : ¬width rows≤2 := by
    intro small
    have cost := occurrence_upper rows 2 ((width_le rows 2).mp small)
    omega
  omega


theorem occurrence_lower_of_satisfied {V : Type} (rows : Formula V) (w : V → Bool)
    (accepted : evaluate .cnf rows w = true) : rows.length ≤ (rows.map List.length).sum := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    have both : rowTruth .cnf (row.map (fun l => l.eval w)) = true ∧ evaluate .cnf rest w = true := by
      simpa only [evaluate,List.all_cons,Bool.and_eq_true] using accepted
    have first : 0 < row.length := by
      cases row with
      | nil =>
        simp only [List.map_nil,rowTruth,List.any_nil,Bool.false_eq_true] at both
        exact False.elim both.1
      | cons l tail => simp
    have tail := ih both.2
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

end NPFormal.ClauseCosts
