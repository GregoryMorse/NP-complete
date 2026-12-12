import PortTape
import NPFormal.Hamiltonian.TypedGraphRoutes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortGraphs
open PortGraph PortNumbering PortTape PortCodec TypedGraphRoutes

theorem liveWidths (f : CNF) (order : RowOrder f) (positive : 0<f.n) : widths f order≠[] := by
  intro blank
  have len := widths_length f order
  rw [blank,List.length_nil] at len
  omega

def sparseAdjacent {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (Width ws) m) (mandatory : Bool) :
    Fin (Order ws m) → Fin (Order ws m) → Bool :=
  let edges := emitNumbered live t mandatory
  fun u v => edges.contains (u,v)

theorem sparse_correct {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (Width ws) m) (mandatory : Bool) :
    sparseAdjacent live t mandatory = numbered live t mandatory := by
  funext u v
  apply Bool.eq_iff_iff.mpr
  rw [sparseAdjacent,List.contains_iff_mem]
  exact emitNumbered_iff live t mandatory u v

def directedGraph (f : CNF) (order : RowOrder f) (mandatory : Bool) (live : 0<f.n) : DirectedSplit.Instance :=
  ⟨Order (widths f order) f.clauses.length,sparseAdjacent (liveWidths f order live) (tape f order) mandatory⟩

def graph (directed : Bool) (f : CNF) (rowOrder : RowOrder f) (mandatory : Bool) (live : 0<f.n) :
    (cycleProblem directed).Instance :=
  let g := directedGraph f rowOrder mandatory live
  if side : directed then ⟨DirectedSplit.sourceGraph g,side.symm⟩
  else ⟨DirectedSplit.targetGraph g,by
    rw [Bool.eq_false_iff.mpr side]
    unfold DirectedSplit.targetGraph
    split <;> rfl⟩

theorem directedGraph_large (f : CNF) (order : RowOrder f) (mandatory : Bool) (live : 0<f.n) :
    2≤(directedGraph f order mandatory live).n := smallOrder (liveWidths f order live) _

def graphWitnesses (directed : Bool) (f : CNF) (order : RowOrder f) (mandatory : Bool) (live : 0<f.n) :
    WitnessEquiv (RootedTour (smallOrder (liveWidths f order live) f.clauses.length)
      (numbered (liveWidths f order live) (tape f order) mandatory))
      (Solutions (cycleProblem directed) (graph directed f order mandatory live)) := by
  let g := directedGraph f order mandatory live
  have large := directedGraph_large f order mandatory live
  have same := sparse_correct (liveWidths f order live) (tape f order) mandatory
  rw [← same]
  change WitnessEquiv (TraversalSymmetry.RootedCycles large g.adjacent) _
  cases directed
  · exact (DirectedSplit.expandedWitnesses large g.adjacent).trans (DirectedSplit.targetWitnesses g large).symm
  · exact (DirectedSplit.sourceWitnesses g large).symm

def PreciselyOne (f : CNF) (w : Fin f.n → Bool) : Prop :=
  ∀ c,PermutationMatrix.ExactlyOne (fun i => (literal_at f c i).eval w)

def exact (directed : Bool) (f : CNF) (order : RowOrder f) (live : 0<f.n) :
    WitnessEquiv {w // PreciselyOne f w} (Solutions (cycleProblem directed) (graph directed f order true live)) :=
  ((bitOrder f order).restrict (PreciselyOne f)
    (fun bits => ∀ c,PermutationMatrix.ExactlyOne ((PortGraph.clauseLayout (tape f order) true).lit bits c))
    (fun b => ⟨fun h c => (clause_exact f order b c).mpr (h c),
       fun h c => (clause_exact f order b c).mp (h c)⟩)).trans
      ((PortNumbering.exact (liveWidths f order live) (tape f order)).trans
        (graphWitnesses directed f order true live))

theorem decision (directed : Bool) (f : CNF) (order : RowOrder f) (live : 0<f.n) :
    Nonempty (Solutions satProblem f) ↔ Nonempty (Solutions (cycleProblem directed) (graph directed f order false live)) := by
  let e := (bitOrder f order).restrict f.Satisfied
    (fun bits => ∀ c,∃ i,(PortGraph.clauseLayout (tape f order) false).lit bits c i=true)
    (fun b => (clauses_decision f order b).symm)
  let g := graphWitnesses directed f order false live
  exact (Iff.intro (fun ⟨w⟩ => ⟨e.encode w⟩) (fun ⟨w⟩ => ⟨e.decode w⟩)).trans
    ((PortNumbering.decision (liveWidths f order live) (tape f order)).trans
      (Iff.intro (fun ⟨w⟩ => ⟨g.encode w⟩) (fun ⟨w⟩ => ⟨g.decode w⟩)))

end NPFormal.PortGraphs
