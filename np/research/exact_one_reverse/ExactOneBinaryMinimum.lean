import NPFormal.TemplateBridge
import ExactOneTerminals

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactOneBinaryMinimum
open GadgetSubstitution TemplateBridge

private def positiveInputs : List Nat := [1,2,3]

private def checked : Bool :=
  let l := literals 2
  l.all (fun a => l.all (fun b => l.all (fun c =>
    positiveInputs.any (fun u => !rowValue .exactOne [a,b,c] u))))

private theorem all_rows_checked : checked = true := by decide

/-- Every signed triple on just the two retained inputs rules out a
    positive OR2 input. Repetitions and opposite occurrences are included. -/
theorem row_rejects_positive (row : List (Signed (Fin 2))) (width : row.length = 3) :
    ∃ u ∈ positiveInputs, rowValue .exactOne row u = false := by
  obtain ⟨a,b,c,rfl⟩ := triple_of_length row width
  have ha := List.all_eq_true.mp all_rows_checked a (literal_mem a)
  have hb := List.all_eq_true.mp ha b (literal_mem b)
  have hc := List.all_eq_true.mp hb c (literal_mem c)
  obtain ⟨u,mem,rejects⟩ := List.any_eq_true.mp hc
  exact ⟨u,mem,by simpa using rejects⟩

theorem no_private_helpers (rows : Formula (Fin 2)) (width : ∀ row ∈ rows, row.length = 3)
    (zero : evaluate .exactOne rows (world 2 0) = false)
    (positive : ∀ u ∈ positiveInputs, evaluate .exactOne rows (world 2 u) = true) : False := by
  cases rows with
  | nil => simp [evaluate] at zero
  | cons row rest =>
    obtain ⟨u,mem,rejects⟩ := row_rejects_positive row (width row (by simp))
    have accepted := List.all_eq_true.mp (positive u mem) row (by simp)
    exact Bool.noConfusion (accepted.symm.trans rejects)

theorem at_least_one_triple {H : Type} (rows : Formula (ExactOneTerminals.Label 2 H))
    (good : ExactOneTerminals.realizes rows) : 1 ≤ rows.length := by
  cases rows with
  | cons => simp
  | nil =>
    obtain ⟨_,impossible⟩ := (good (fun _ => false)).mpr ⟨fun _ => false,rfl⟩
    contradiction

end NPFormal.ExactOneBinaryMinimum
