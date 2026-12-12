import OptionalBlocks
import TerminalRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OptionalRoutes
open TypedGraphRoutes TerminalPort SatCycleSuffixes OptionalTape
open ExactOneSizes (nonunit sourceGates)

def symmetric (f : CNF) :
    WitnessEquiv (Solutions SymmetricGraphs.problem (sym .optional f)) (OptionalCount.Tags f) := by
  by_cases zero : f.n=0
  · erw [sym,ite_eq_left zero]
    apply (symmetricSat.witnesses f).symm.trans
    apply OptionalCount.singleton
    intro w
    by_cases ok : ExactOneEmission.bad f=false
    · have eq : f.clauses.length=0 := by rw [SatPorts.good_zero_clauses f ok zero]; rfl
      have empty (m : Nat) (z : m=0) (q : Fin m → Nat) :
          PrivateBlocks.product m q=1 := by subst m; rfl
      exact empty _ eq _
    · exact (SatPorts.empty_clause_false f (Bool.eq_true_of_ne_false ok) w).elim
  · erw [sym,ite_eq_right zero]
    exact (TerminalPort.toSymmetric.witnesses _).symm.trans (OptionalCount.tags true f)

variable {P Q R : Problem}

/-- Uniformity is required on the tape actually sent to the ports. -/
def countedVia (head : ParsimoniousReduction P satProblem)
    (ports : DecisionReduction satProblem Q)
    (codec : ∀ f, WitnessEquiv (Solutions Q (ports.map f)) (OptionalCount.Tags f))
    (tail : ParsimoniousReduction Q R) (p : P.Instance) (q : Nat)
    (same : ∀ w : Model (ClauseFrontier.output (head.map p)),
      weight (ClauseFrontier.output (head.map p)) w.val=q) :
    WitnessEquiv (Solutions R ((decisionVia head ports tail).map p)) (Solutions P p × Fin q) :=
  let f := ClauseFrontier.output (head.map p)
  (tail.witnesses (ports.map f)).symm.trans ((codec f).trans
    ((CountedProjection.constantTags _ _ same).trans
      (((head.trans ClauseFrontier.reduction).witnesses p).symm.product (WitnessEquiv.refl _))))

def directedVia (head : ParsimoniousReduction P satProblem)
    (tail : ParsimoniousReduction (cycleProblem true) R) :=
  countedVia head (SatPorts.decision true) (OptionalCount.tags true) tail

def symmetricVia (head : ParsimoniousReduction P satProblem)
    (tail : ParsimoniousReduction SymmetricGraphs.problem R) :=
  countedVia head optionalSymmetric symmetric tail

/-- This bound even lets the comparison layout add independent tag bits.
Both layouts have to realize the requested contract separately. -/
theorem minimum (k : End) (f : CNF) (ys : ClauseFrontier.Tape f.n)
    (small : ClauseFrontier.Smaller (ClauseFrontier.rows f) ys)
    (empty : []∈ys → []∈ClauseFrontier.rows f)
    (extra : Nat) (g : CNF) (h : Shape ys extra g) (b : Plan) :
    better (measured k .optional (ClauseFrontier.output f)) (measured k b g) :=
  optimal k _ _ (comparison f ys small empty false extra (fun impossible => by cases impossible) g h)
    _ _ (by decide) (fun _ => rfl)

theorem saved (f : CNF) (good : ExactOneEmission.bad f=false) :
    let m := f.clauses.length
    let u := nonunit f.clauses
    let g := sourceGates true f
    (core .terminal f).1=(core .optional f).1+6*m+39*g ∧
    (core .terminal f).2+2*u=(core .optional f).2+13*m+79*g := by
  have full : []∉f.clauses := fun h => Bool.noConfusion (good.symm.trans ((reject f).mpr h))
  have eq : SatPortSizes.literals f=f.clauses.length+nonunit f.clauses+sourceGates true f := by
    simp only [SatPortSizes.literals,nonunit,sourceGates,ite_true]
    generalize f.clauses = xs at full ⊢
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      have nz : 0<x.length := List.length_pos_iff.mpr (fun z => full (by simp [z]))
      have next := ih (fun h => full (List.mem_cons_of_mem _ h))
      by_cases h : 2≤x.length <;> simp [h] <;> omega
  simp only [core,vars,triples]
  omega

end NPFormal.OptionalRoutes
