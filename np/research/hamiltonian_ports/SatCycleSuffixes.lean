import SatPorts
import DirectedUndirectedPaths
import FixedCyclePaths
import RegisteredLongestPath
import SplitCycleDestinations
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatCycleSuffixes
open TypedGraphRoutes

def directedView : ParsimoniousReduction (cycleProblem true) DirectedSplit.problem where
  map g := ⟨g.val.n,g.val.adjacent⟩
  witnesses g := by
    rcases g with ⟨⟨n,d,a⟩,orientation⟩
    change d=true at orientation
    subst d
    exact ⟨fun w => ⟨w.val,w.property⟩,fun w => ⟨w.val,w.property⟩,fun _ => rfl,fun _ => rfl⟩

def forgetSymmetry : ParsimoniousReduction SymmetricGraphs.problem (cycleProblem false) where
  map g := ⟨SymmetricGraphs.graph g,rfl⟩
  witnesses _ := WitnessEquiv.refl _

def splitView : ParsimoniousReduction DirectedSplit.problem SymmetricGraphs.problem where
  map := SplitCycleDestinations.split
  witnesses := SplitCycleDestinations.splitWitnesses

def split : ParsimoniousReduction (cycleProblem true) (cycleProblem false) :=
  directedView.trans (splitView.trans forgetSymmetry)

def symmetricOutput (f : CNF) : SymmetricGraphs.Instance :=
  if ok : ExactOneEmission.bad f=false then
    if live : 0<f.n then
      SplitCycleDestinations.split
        (PortGraphs.directedGraph (SatPortClauses.tripleInput f ok) (SatPortClauses.rowOrder f ok) true
          (SatPorts.exactInput_live f ok live))
    else ⟨3,fun u v => u != v,fun u v => by rw [bne_comm]⟩
  else ⟨0,fun u _ => Fin.elim0 u,fun u _ => Fin.elim0 u⟩

theorem symmetric_graph (f : CNF) :
    (forgetSymmetry.map (symmetricOutput f)) = (SatPorts.exact false).map f := by
  apply Subtype.ext
  by_cases ok : ExactOneEmission.bad f=false
  · by_cases live : 0<f.n
    · simp only [symmetricOutput,SatPorts.exact,SatPorts.output,dite_eq_left ok,dite_eq_left live,ite_true]
      exact SplitCycleDestinations.split_graph _
    · simp only [symmetricOutput,SatPorts.exact,SatPorts.output,dite_eq_left ok,dite_eq_right live] <;> rfl
  · simp only [symmetricOutput,SatPorts.exact,SatPorts.output,dite_eq_right ok] <;> rfl

def symmetricSat : ParsimoniousReduction satProblem SymmetricGraphs.problem where
  map := symmetricOutput
  witnesses f := by
    have e := (SatPorts.exact false).witnesses f
    rw [← symmetric_graph f] at e
    exact e.trans (forgetSymmetry.witnesses (symmetricOutput f)).symm

def symmetricThree : ParsimoniousReduction NumericRoutes.threeSatProblem SymmetricGraphs.problem :=
  TypedCNF.inclusion.trans symmetricSat

def directedPath : ParsimoniousReduction (cycleProblem true) PathCycleSemantics.problem :=
  directedView.trans DirectedCyclePaths.reduction

def fixedPath : ParsimoniousReduction (cycleProblem true) FixedCyclePaths.problem :=
  directedView.trans FixedCyclePaths.reduction

def undirectedPathProblem : Problem where
  Instance := {g : HamiltonianEncoding.Instance // g.directed=false}
  Witness g := PathCycleSemantics.problem.Witness g.val
  valid g := PathCycleSemantics.problem.valid g.val

theorem path_undirected (g : DirectedSplit.Instance) : (DirectedUndirectedPaths.target g).directed=false := by
  unfold DirectedUndirectedPaths.target
  split <;> rfl

def undirectedPath : ParsimoniousReduction (cycleProblem true) undirectedPathProblem where
  map g := ⟨DirectedUndirectedPaths.target (directedView.map g),path_undirected _⟩
  witnesses g := (directedView.witnesses g).trans (DirectedUndirectedPaths.reduction.witnesses (directedView.map g))

def longestPath : ParsimoniousReduction undirectedPathProblem RegisteredLongestPath.problem where
  map g := RegisteredLongestPath.target g.val
  witnesses g := RegisteredLongestPath.witnesses g.val g.property

def longestCycle : ParsimoniousReduction SymmetricGraphs.problem SpanningLongestCycle.problem where
  map g := SpanningLongestCycle.target (SymmetricGraphs.graph g)
  witnesses g := SpanningLongestCycle.witnesses (SymmetricGraphs.graph g) rfl

def chainedOutput (f : CNF) : (cycleProblem false).Instance :=
  split.map ((SatPorts.exact true).map f)

theorem direct_live_or_false (f : CNF) (regular : 0<f.n ∨ ExactOneEmission.bad f=true) :
    (SatPorts.exact false).map f = chainedOutput f := by
  apply Subtype.ext
  by_cases ok : ExactOneEmission.bad f=false
  · have live : 0<f.n := regular.resolve_right (by rw [ok]; decide)
    simp only [chainedOutput,SatPorts.exact,SatPorts.output,dite_eq_left ok,dite_eq_left live,ite_true]
    exact (SplitCycleDestinations.split_graph _).symm
  · simp only [chainedOutput,SatPorts.exact,SatPorts.output,dite_eq_right ok]
    change (⟨0,false,fun i _ => Fin.elim0 i⟩ : HamiltonianEncoding.Instance) =
      ⟨0,false,fun i => Fin.elim0 i⟩
    congr
    funext i v
    exact Fin.elim0 i

theorem empty_true_sizes (f : CNF) (ok : ExactOneEmission.bad f=false) (noVars : f.n=0) :
    let direct := ((SatPorts.exact false).map f).val
    let chain := (chainedOutput f).val
    direct.n=3 ∧ (FiniteGraphCounts.edges direct.adjacent).length=3 ∧
      chain.n=6 ∧ (FiniteGraphCounts.edges chain.adjacent).length=6 := by
  have dead : ¬ 0<f.n := by omega
  have empty (directed : Bool) : (SatPorts.exact directed).map f=SatPorts.emptyConjunction directed := by
    simp only [SatPorts.exact,SatPorts.output,dite_eq_left ok,dite_eq_right dead]
  dsimp only [chainedOutput]
  rw [empty false,empty true]
  decide

/-- Compare the two registered layouts on every input, including their different tiny witnesses. -/
theorem direct_dominates_split (f : CNF) :
    let direct := ((SatPorts.exact false).map f).val
    let chain := (chainedOutput f).val
    direct.n≤chain.n ∧
      (FiniteGraphCounts.edges direct.adjacent).length≤(FiniteGraphCounts.edges chain.adjacent).length := by
  by_cases regular : 0<f.n ∨ ExactOneEmission.bad f=true
  · dsimp only
    rw [direct_live_or_false f regular]
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  · have ok : ExactOneEmission.bad f=false := Bool.eq_false_iff.mpr (fun h => regular (.inr h))
    have noVars : f.n=0 := by omega
    obtain ⟨h₁,h₂,h₃,h₄⟩ := empty_true_sizes f ok noVars
    constructor <;> omega

end NPFormal.SatCycleSuffixes
