import Std

namespace NPFormal

def bitValue (a : Int) (b : Bool) : Int := if b then a else 0
def lowerTerm (a : Int) (p : Option Bool) : Int :=
  match p with
  | some b => bitValue a b
  | none => if a < 0 then a else 0

def Extends : List (Option Bool) → List Bool → Prop
  | [], [] => True
  | p :: ps, b :: bs => (p = none ∨ p = some b) ∧ Extends ps bs
  | _, _ => False

def rowValue : List Int → List Bool → Int
  | a :: row, b :: bits => bitValue a b + rowValue row bits
  | _, _ => 0

def rowLower : List Int → List (Option Bool) → Int
  | a :: row, p :: assumed => lowerTerm a p + rowLower row assumed
  | _, _ => 0

theorem lowerTerm_le (a : Int) (p : Option Bool) (b : Bool)
    (h : p = none ∨ p = some b) : lowerTerm a p ≤ bitValue a b := by
  rcases h with rfl | rfl
  · cases b <;> by_cases ha : a < 0 <;> simp [lowerTerm, bitValue, ha] <;> omega
  · exact Int.le_refl _

theorem rowLower_le (row : List Int) (assumed : List (Option Bool)) (bits : List Bool)
    (h : Extends assumed bits) : rowLower row assumed ≤ rowValue row bits := by
  induction row generalizing assumed bits with
  | nil => simp [rowLower, rowValue]
  | cons a row ih =>
    cases assumed with
    | nil => cases bits <;> simp_all [Extends, rowLower, rowValue]
    | cons p ps =>
      cases bits with
      | nil => simp [Extends] at h
      | cons b bs =>
        have ht := lowerTerm_le a p b h.1
        have hs := ih ps bs h.2
        simp only [rowLower, rowValue]
        omega

/-- A checked row minimum above the RHS excludes every completion of those
assumptions. Negating their conjunction is therefore a sound SAT reason. -/
theorem row_conflict_sound (row : List Int) (assumed : List (Option Bool)) (rhs : Int)
    (certificate : rowLower row assumed > rhs) :
    ∀ bits, Extends assumed bits → ¬rowValue row bits ≤ rhs := by
  intro bits h feasible
  have := rowLower_le row assumed bits h
  omega

end NPFormal
