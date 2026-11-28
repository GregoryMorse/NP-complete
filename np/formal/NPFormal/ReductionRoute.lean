import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ReductionRoute

/-- The endpoints of every consecutive step agree by construction. -/
inductive Route : Problem → Problem → Type 1 where
  | identity (P : Problem) : Route P P
  | cons {P Q R : Problem} (step : UniformReduction P Q) (remaining : Route Q R) : Route P R

def compile {P Q : Problem} : Route P Q → UniformReduction P Q
  | .identity P => (ParsimoniousReduction.refl P).toUniform
  | .cons step remaining => step.trans (compile remaining)

/-- Evaluate a route's multiplicities on the actual intermediate instances. -/
def factorTrace {P Q : Problem} : Route P Q → P.Instance → List Nat
  | .identity _, _ => []
  | .cons step remaining, input => step.factor input :: factorTrace remaining (step.map input)

def evaluate {P Q : Problem} : Route P Q → P.Instance → Q.Instance
  | .identity _, input => input
  | .cons step remaining, input => evaluate remaining (step.map input)

theorem map_eq {P Q : Problem} (route : Route P Q) (input : P.Instance) :
    (compile route).map input = evaluate route input := by
  induction route with
  | identity => rfl
  | cons step remaining ih => exact ih (step.map input)

theorem factor_eq {P Q : Problem} (route : Route P Q) (input : P.Instance) :
    (compile route).factor input=(factorTrace route input).prod := by
  induction route with
  | identity => rfl
  | cons step remaining ih =>
    change step.factor input*(compile remaining).factor (step.map input)=_
    rw [ih (step.map input)]
    rfl

def witnessed {P Q : Problem} (route : Route P Q) (input : P.Instance) :
    WitnessEquiv (Solutions Q (evaluate route input))
      (Solutions P input × Fin (factorTrace route input).prod) := by
  rw [← map_eq, ← factor_eq]
  exact (compile route).witnesses input

def exactWitnesses {P Q : Problem} (route : Route P Q) (input : P.Instance)
    (one : (factorTrace route input).prod=1) :
    WitnessEquiv (Solutions P input) (Solutions Q (evaluate route input)) :=
  (((witnessed route input).trans ((WitnessEquiv.refl _).product (WitnessEquiv.finCast one))).trans
    (unitProduct _)).symm

theorem counted {P Q : Problem} (route : Route P Q) (input : P.Instance)
    [BEq (Solutions P input)] [LawfulBEq (Solutions P input)]
    (source : Enumeration (Solutions P input))
    (target : Enumeration (Solutions Q (evaluate route input))) :
    target.values.length=source.values.length*(factorTrace route input).prod :=
  uniform_count_eq (witnessed route input) source target

theorem recover {P Q : Problem} (route : Route P Q) (input : P.Instance)
    [BEq (Solutions P input)] [LawfulBEq (Solutions P input)]
    (source : Enumeration (Solutions P input))
    (target : Enumeration (Solutions Q (evaluate route input))) :
    target.values.length/(factorTrace route input).prod=source.values.length := by
  have positive : 0<(factorTrace route input).prod := by
    rw [← factor_eq]
    exact (compile route).positive input
  exact uniform_count_recover (witnessed route input) positive source target

end NPFormal.ReductionRoute
