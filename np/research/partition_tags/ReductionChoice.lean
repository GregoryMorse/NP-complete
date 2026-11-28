import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ReductionChoice

/-- A candidate carries its individual-witness proof with its actual output. -/
structure Candidate (P Q : Problem) (input : P.Instance) where
  destination : Q.Instance
  witnesses : WitnessEquiv (Solutions P input) (Solutions Q destination)

def prefer {P Q : Problem} {input : P.Instance} (cost : Q.Instance → Nat)
    (a b : Candidate P Q input) : Candidate P Q input :=
  if cost a.destination≤cost b.destination then a else b

theorem prefer_left {P Q : Problem} {input : P.Instance} (cost : Q.Instance → Nat)
    (a b : Candidate P Q input) : cost (prefer cost a b).destination≤cost a.destination := by
  unfold prefer
  split <;> simp_all <;> omega

theorem prefer_right {P Q : Problem} {input : P.Instance} (cost : Q.Instance → Nat)
    (a b : Candidate P Q input) : cost (prefer cost a b).destination≤cost b.destination := by
  unfold prefer
  split <;> simp_all

theorem prefer_min {P Q : Problem} {input : P.Instance} (cost : Q.Instance → Nat)
    (a b : Candidate P Q input) :
    cost (prefer cost a b).destination=min (cost a.destination) (cost b.destination) := by
  unfold prefer
  split
  · rename_i order
    exact (Nat.min_eq_left order).symm
  · rename_i order
    exact (Nat.min_eq_right (by omega)).symm

def reduction {P Q : Problem} (candidates : ∀ input : P.Instance,Candidate P Q input) :
    ParsimoniousReduction P Q where
  map input := (candidates input).destination
  witnesses input := (candidates input).witnesses

end NPFormal.ReductionChoice
