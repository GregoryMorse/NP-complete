import ChoiceTradeoff
import NPFormal.GraphSubset.SetPackingSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open NumericRoutes

/-- All four adapters preserve ordinary subset witnesses bijectively. -/
def graph (k : SubsetDuality.Kind) : ParsimoniousReduction IS (SubsetDuality.problem k) :=
  SubsetDuality.reduction .independent k

def packing := SetPackingBridge.toPacking

theorem coverVector (q : SubsetDuality.Instance) :
    vector ((graph .cover).map q) =
      (q.graph.n,GraphComplements.edgeCount q.graph,(q.graph.n : Int)-q.bound) := rfl

theorem cliqueVector (q : SubsetDuality.Instance) :
    vector ((graph .clique).map q) =
      (q.graph.n,q.graph.n*(q.graph.n-1)/2-GraphComplements.edgeCount q.graph,q.bound) :=
  congrArg (fun m => (q.graph.n,m,q.bound)) (GraphComplements.edge_count q.graph)

theorem packingVector (q : SubsetDuality.Instance) :
    let a := SetPackingBridge.incidence q
    (a.rows,a.elements,SetPackingBridge.incidences a,a.bound)=
      (q.graph.n,GraphComplements.edgeCount q.graph,2*GraphComplements.edgeCount q.graph,q.bound) := by
  dsimp only
  rw [SetPackingBridge.incidence_total]
  rfl

def forget : ParsimoniousReduction threeSatProblem satProblem where
  map p := p.val
  witnesses _ := WitnessEquiv.refl _

section
variable {S T : Problem} (before : ParsimoniousReduction S threeSatProblem)
    (after : ParsimoniousReduction IS T)

def viaDecision : DecisionReduction S T where
  map p := after.map (decision.map (before.map p).val)
  correct p := (before.toDecision.correct p).trans
    ((decision.correct (before.map p).val).trans (after.toDecision.correct _))

def viaExact := ((before.trans forget).trans plain).trans after

def viaStrict :=
  ((before.trans forget).toUniform.trans twice).trans after.toUniform

theorem exactCount (p : S.Instance)
    [BEq (Solutions T ((viaExact before after).map p))]
    [LawfulBEq (Solutions T ((viaExact before after).map p))]
    (a : Enumeration (Solutions S p)) (b : Enumeration (Solutions T ((viaExact before after).map p))) :
    a.values.length=b.values.length :=
  witness_count_eq ((viaExact before after).witnesses p) a b

theorem doubleCount (p : S.Instance) [BEq (Solutions S p)] [LawfulBEq (Solutions S p)]
    (a : Enumeration (Solutions S p)) (b : Enumeration (Solutions T ((viaStrict before after).map p))) :
    b.values.length=a.values.length*2 ∧ b.values.length/2=a.values.length :=
  ⟨uniform_count_eq ((viaStrict before after).witnesses p) a b,
   uniform_count_recover ((viaStrict before after).witnesses p) (by exact (viaStrict before after).positive p) a b⟩
end

end SubsetChoices
