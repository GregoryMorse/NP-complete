import NPFormal.Witness

namespace NPFormal

/-- Finite incidence matrices preserve indexed empty/equal rows and all
declared elements. A signed bound also represents impossible negative k. -/
structure SetInstance where
  elements : Nat
  rows : Nat
  incidence : Fin elements → Fin rows → Bool
  bound : Int

def chosen {n : Nat} (s : Fin n → Bool) : Nat := (List.ofFn s).countP id

def Covers (i : SetInstance) (s : Fin i.rows → Bool) : Prop :=
  (chosen s : Int) ≤ i.bound ∧ ∀ u, ∃ r, s r = true ∧ i.incidence u r = true

def Hits (i : SetInstance) (s : Fin i.elements → Bool) : Prop :=
  (chosen s : Int) ≤ i.bound ∧ ∀ r, ∃ u, s u = true ∧ i.incidence u r = true

def transpose (i : SetInstance) : SetInstance :=
  ⟨i.rows, i.elements, fun r u => i.incidence u r, i.bound⟩

theorem transpose_transpose (i : SetInstance) : transpose (transpose i) = i := rfl

def coverProblem : Problem where
  Instance := SetInstance
  Witness i := Fin i.rows → Bool
  valid := Covers

def hittingProblem : Problem where
  Instance := SetInstance
  Witness i := Fin i.elements → Bool
  valid := Hits

def coverToHitting : ParsimoniousReduction coverProblem hittingProblem where
  map := transpose
  witnesses _ := ⟨fun w => ⟨w.val,w.property⟩, fun w => ⟨w.val,w.property⟩,
    fun _ => rfl, fun _ => rfl⟩

def hittingToCover : ParsimoniousReduction hittingProblem coverProblem where
  map := transpose
  witnesses _ := ⟨fun w => ⟨w.val,w.property⟩, fun w => ⟨w.val,w.property⟩,
    fun _ => rfl, fun _ => rfl⟩

end NPFormal
