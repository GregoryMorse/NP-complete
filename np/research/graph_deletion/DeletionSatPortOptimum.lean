import DeletionSatDivision
import DeletionPortLayout
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSatPortOptimum
open DeletionFan (Fan edge edge_member)
open DeletionPorts (accepts emittedVertices emittedEdges)
open DeletionPortSwitches (Islands)
open DeletionSatSource (Tables Live coreWitnesses)
open DeletionTupleGraph (baseEdges conflict fan owner clique_blocks)

abbrev Widths (p : CNF) := Fin (baseEdges (Tables p)).length → Nat

def layout (p : CNF) (width : Widths p) : Fan (conflict (Tables p)).n :=
  {fan (Tables p) with width := width}

def marked (p : CNF) (width : Widths p) (i : Fin (layout p width).edges.length) : Bool :=
  DeletionSatDivision.marked p i && decide (width i=1)

def islands (p : CNF) (width : Widths p) : Islands (layout p width) where
  marked := marked p width
  thin _ mark := of_decide_eq_true ((Bool.and_eq_true _ _).mp mark).2
  separate a b mark same := DeletionSatDivision.separated p a b ((Bool.and_eq_true _ _).mp mark).1 same

def certificate (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i) :
    DeletionPortProduct.Certificate (layout p width) (islands p width) (TableIncidence.order (Tables p)) where
  owner := owner (Tables p)
  fits := DeletionSatSource.capacity p live
  blocks := clique_blocks (Tables p)
  positive := positive
  oneBlock i mark :=
    (DeletionSatDivision.certificate p live).oneBlock i ((Bool.and_eq_true _ _).mp mark).1
  protects i absent thin same := by
    have missing : DeletionSatDivision.marked p i=false := by
      change (DeletionSatDivision.marked p i && decide (width i=1))=false at absent
      change width i=1 at thin
      simpa [thin] using absent
    exact (DeletionSatDivision.certificate p live).protects i missing rfl same

abbrev Budget (p : CNF) := (conflict (Tables p)).n-TableIncidence.order (Tables p)

abbrev TargetWords (p : CNF) (width : Widths p) := {w // accepts (layout p width) (Budget p) w}

abbrev ThinCount (p : CNF) (width : Widths p) := SupportCompression.size (marked p width)

def witnesses (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i) :
    WitnessEquiv (TargetWords p width) (Solutions satProblem p × Fin (2^ThinCount p width)) :=
  (DeletionPortProduct.witnesses (certificate p live width positive)).trans
    ((coreWitnesses p live).symm.product
      ((DeletionSatDivision.tagWords (islands p width)).trans (BitCodes.equivalence (ThinCount p width))))

theorem count_law (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i)
    [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p)) (target : Enumeration (TargetWords p width)) :
    target.values.length=source.values.length*2^ThinCount p width :=
  uniform_count_eq (witnesses p live width positive) source target

theorem reference_eq (p : CNF) (width : Widths p) :
    DeletionPortLayout.reference (layout p width) (DeletionSatDivision.marked p)=fan (Tables p) := by
  apply congrArg (fun r : Widths p => Fan.mk (baseEdges (Tables p)) r (fan (Tables p)).loopless)
  funext i
  rw [DeletionSatDivision.marked_iff p i]
  exact (DeletionTupleGraph.width_from_isolation (Tables p) i).symm

/-- At a satisfiable input, simultaneous exact-count minima over the fixed
    base, the tight bound and arbitrary positive symmetric connector widths. -/
theorem minimum (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i)
    (model : Solutions satProblem p) (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (TargetWords p width)) (exactCount : target.values.length=source.values.length) :
    (emittedVertices (DeletionSatSource.output p).graph).length≤(emittedVertices (layout p width)).length ∧
    (emittedEdges (DeletionSatSource.output p).graph).length≤(emittedEdges (layout p width)).length := by
  have same : DeletionSatSource.output p=DeletionSatSource.liveTarget p := ite_eq_right live
  rw [same]
  let covers := source.map (coreWitnesses p live)
  have positiveCount : 0<covers.values.length :=
    List.length_pos_of_mem (covers.complete ((coreWitnesses p live).encode model))
  have exactCovers : target.values.length=covers.values.length :=
    exactCount.trans (List.length_map _).symm
  have marks (i : Fin (layout p width).edges.length) (pair : DeletionSatDivision.marked p i=true)
      (thin : (layout p width).width i=1) : (islands p width).marked i=true := by
    change (DeletionSatDivision.marked p i && decide (width i=1))=true
    simp [pair,show width i=1 from thin]
  have lower := DeletionPortLayout.size_lower (certificate p live width positive)
    (DeletionSatDivision.marked p) marks covers target positiveCount exactCovers
  change (emittedVertices (fan (Tables p))).length≤_ ∧ (emittedEdges (fan (Tables p))).length≤_
  rw [reference_eq p width] at lower
  exact lower

end NPFormal.DeletionSatPortOptimum
