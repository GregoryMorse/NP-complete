import TripleMinimum
import NPFormal.MajorityClosure

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.TripleWidth
open MajorityClosure

private theorem not_closed (exact : Bool) :
    ¬ Closed (fun w : TripleMinimum.Word => TripleMinimum.good exact w = true) := by
  intro closed
  let a := TripleMinimum.bits 1
  let b := TripleMinimum.bits 2
  let c := TripleMinimum.bits 4
  have ga : TripleMinimum.good exact a = true := by cases exact <;> decide
  have gb : TripleMinimum.good exact b = true := by cases exact <;> decide
  have gc : TripleMinimum.good exact c = true := by cases exact <;> decide
  have bad : TripleMinimum.good exact (combine a b c) = false := by cases exact <;> decide
  have unsound := closed a b c ga gb gc
  change TripleMinimum.good exact (combine a b c) = true at unsound
  rw [bad] at unsound
  contradiction

/-- Even unbounded existential auxiliary variables cannot make the encoding
binary when the projected relation on the three named labels is retained. -/
theorem projected_width_minimum {W : Type} (exact : Bool) (rows : GadgetSubstitution.Formula W)
    (retain : Fin 3 → W)
    (correct : ∀ w, TripleMinimum.good exact w = true ↔ Projected rows retain w) :
    ∃ row ∈ rows, 3 ≤ row.length :=
  width_lower _ (not_closed exact) rows retain correct

theorem counted_width_minimum {n : Nat} (exact : Bool)
    (rows : GadgetSubstitution.Formula (Fin n)) (retain : Fin 3 → Fin n) (factor : Nat)
    (positive : 0 < factor)
    (counted : Counted (fun w => TripleMinimum.good exact w = true) rows retain factor) :
    ∃ row ∈ rows, 3 ≤ row.length :=
  counted_width_lower _ (not_closed exact) rows retain factor positive counted

end NPFormal.TripleWidth
