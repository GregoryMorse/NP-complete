import SatCycleSuffixSizes
import ExactOneSizes
import ClauseMaxSat
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TerminalPort
open TypedGraphRoutes SatPortClauses SatCycleSuffixes SatCycleSuffixSizes
open ExactOneSizes (sourceGates nonunit)

def tape (f : CNF) := ofTriples (ExactOneEmission.output true f)
def vars (f : CNF) := f.n + 4*sourceGates true f + nonunit f.clauses
def triples (f : CNF) := f.clauses.length + 3*sourceGates true f

theorem tape_sizes (f : CNF) (ok : ExactOneEmission.bad f=false) :
    (tape f).n=vars f ∧ (tape f).clauses.length=triples f ∧
    SatPortSizes.literals (tape f)=3*triples f := by
  have data := ExactOneSizes.output_parameters true f
  simp only [ExactOneSizes.parameters,ok,Bool.false_eq_true,ite_false,ite_true,
    ExactOneSizes.headerCount,ExactOneEmission.anchored,Bool.not_true,Bool.false_and,
    Nat.mul_zero,Nat.add_zero,Nat.zero_add,Prod.mk.injEq] at data
  have lit {n : Nat} (ts : List (TripleBridge.Triple n)) :
      ((ts.map TripleBridge.Triple.literals).map List.length).sum=3*ts.length := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons,TripleBridge.Triple.literals,List.length_cons,List.length_nil] at *
      omega
  refine ⟨data.1,?_,?_⟩
  · simp only [tape,ofTriples,List.length_map,triples,data.2.1]
  · simp only [SatPortSizes.literals,tape,ofTriples,lit,triples,data.2.1]

def inputWitnesses (f : CNF) :
    WitnessEquiv (Solutions satProblem f) {bits // PortGraphs.PreciselyOne (tape f) bits} :=
  ((ExactOneWitnesses.exact true).witnesses f).trans
    ((WitnessEquiv.refl _).restrict _ _ (fun b => (triples_exact (ExactOneEmission.output true f) b).symm))

theorem positive (f : CNF) (ok : ExactOneEmission.bad f=false) (live : 0<f.n) :
    0<(tape f).n := by
  rw [(tape_sizes f ok).1,vars]
  omega

/-- Feed the anchor-free terminal tape into the existing numbered mandatory ports.
    Keep the registered constants on rejection and on the empty universe. -/
def directed : ParsimoniousReduction satProblem (cycleProblem true) where
  map f := if ok : ExactOneEmission.bad f=false then
             if live : 0<f.n then
               PortGraphs.graph true (tape f) (WitnessEquiv.refl _) true (positive f ok live)
             else SatPorts.emptyConjunction true
           else SatPorts.impossible true
  witnesses f := by
    by_cases ok : ExactOneEmission.bad f=false
    · by_cases live : 0<f.n
      · simp only [dite_eq_left ok,dite_eq_left live]
        exact (inputWitnesses f).trans
          (PortGraphs.exact true (tape f) (WitnessEquiv.refl _) (positive f ok live))
      · simpa only [dite_eq_left ok,dite_eq_right live] using
          SatPorts.emptyWitnesses true f ok (by omega)
    · simpa only [dite_eq_right ok] using SatPorts.impossibleWitnesses true f (Bool.eq_true_of_ne_false ok)

def toSymmetric := directedView.trans splitView

/-- The three-vertex constant is smaller than splitting the directed constant. -/
def symmetric : ParsimoniousReduction satProblem SymmetricGraphs.problem where
  map f := if f.n=0 then symmetricSat.map f else toSymmetric.map (directed.map f)
  witnesses f := by
    split
    · exact symmetricSat.witnesses f
    · exact (directed.trans toSymmetric).witnesses f

def optionalSymmetric : DecisionReduction satProblem SymmetricGraphs.problem where
  map f := if f.n=0 then symmetricSat.map f else toSymmetric.map ((SatPorts.decision true).map f)
  correct f := by
    split
    · exact symmetricSat.preserves_decision f
    · exact ((SatPorts.decision true).correct f).trans (toSymmetric.preserves_decision _)

variable {P Q R : Problem}

def decisionVia (head : ParsimoniousReduction P satProblem) (ports : DecisionReduction satProblem Q)
    (tail : ParsimoniousReduction Q R) : DecisionReduction P R where
  map p := tail.map (ports.map (ClauseFrontier.output (head.map p)))
  correct p := ((head.trans ClauseFrontier.reduction).preserves_decision p).trans
    ((ports.correct _).trans (tail.preserves_decision _))

def exactVia (head : ParsimoniousReduction P satProblem) (tail : ParsimoniousReduction satProblem Q) :=
  ClauseMaxSat.exactRoute head tail

def strictVia (head : ParsimoniousReduction P satProblem) (tail : ParsimoniousReduction satProblem Q) :=
  ClauseMaxSat.tagged head tail

inductive Plan where
  | optional
  | terminal
  | pinned
  deriving DecidableEq

def graph (plan : Plan) (f : CNF) : (cycleProblem true).Instance :=
  match plan with
  | .optional => (SatPorts.decision true).map f
  | .terminal => directed.map f
  | .pinned => (SatPorts.exact true).map f

def sym (plan : Plan) (f : CNF) : SymmetricGraphs.Instance :=
  if f.n=0 then symmetricSat.map f else toSymmetric.map (graph plan f)

theorem pinned_sym (f : CNF) : sym .pinned f=symmetricSat.map f := by
  unfold sym
  by_cases nz : f.n=0
  · erw [ite_eq_left nz]
  · erw [ite_eq_right nz]
    have live : 0<f.n := by omega
    by_cases ok : ExactOneEmission.bad f=false
    · simp only [graph,symmetricSat,symmetricOutput,SatPorts.exact,SatPorts.output,
        dite_eq_left ok,dite_eq_left live,ite_true]
      rfl
    · simp only [graph,symmetricSat,symmetricOutput,SatPorts.exact,SatPorts.output,dite_eq_right ok]
      change (⟨0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩ : SymmetricGraphs.Instance) = _
      congr
      funext i
      exact Fin.elim0 i

theorem terminal_sym (f : CNF) : sym .terminal f=symmetric.map f := rfl
theorem optional_sym (f : CNF) : sym .optional f=optionalSymmetric.map f := rfl

end NPFormal.TerminalPort
