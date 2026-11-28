import DeletionFanLayout
import DeletionFanInventory
import DeletionSatPortOptimum
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSatFanOptimum
open DeletionFan (Mode edge emittedVertices emittedEdges)
open DeletionFanLayout (CoreWords TargetWords width_lower widths_size_lower)
open DeletionSatSource (Tables Live coreWitnesses)
open DeletionTupleGraph (fan)
open DeletionSatPortOptimum (Widths layout Budget)

theorem tight_inventory (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i)
    (mode : Mode) (w : TargetWords (layout p width) mode (Budget p)) :
    DeletionFanInventory.Inventory (layout p width) w.val (Budget p) (DeletionSatPortOptimum.marked p width) := by
  let c := DeletionSatPortOptimum.certificate p live width positive
  exact DeletionFanInventory.inventory _ c.owner c.blocks c.fits c.positive _ c.protects mode w.val w.property

theorem thin_pair (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i)
    (core : CoreWords (layout p width) (Budget p)) (i : Fin (layout p width).edges.length)
    (unused : DeletionSatDivision.marked p i=true) (thin : (layout p width).width i=1) :
    DeletionFanSingle.Isolated (layout p width) i ∧
      core.val (edge (layout p width) i).1=(false == core.val (edge (layout p width) i).2) := by
  let b := DeletionSatPortOptimum.islands p width
  let c := DeletionSatPortOptimum.certificate p live width positive
  have mark : b.marked i=true := by
    change (DeletionSatDivision.marked p i && decide (width i=1))=true
    simp [unused,show width i=1 from thin]
  refine ⟨?_,DeletionPortProduct.one_selected c core (i,false) mark⟩
  intro a z selected equal
  exact b.separate a z (selected.symm ▸ mark) equal

/-- Exact positive counts require the registered minimum widths for both
    forest deletion and odd-cycle deletion over the fixed SAT fan base. -/
theorem minimum (p : CNF) (live : Live p) (width : Widths p) (positive : ∀ i,1≤width i)
    (mode : Mode) (model : Solutions satProblem p) (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (TargetWords (layout p width) mode (Budget p)))
    (exactCount : target.values.length=source.values.length) :
    (emittedVertices (DeletionSatSource.output p).graph).length≤(emittedVertices (layout p width)).length ∧
    (emittedEdges (DeletionSatSource.output p).graph).length≤(emittedEdges (layout p width)).length := by
  have same : DeletionSatSource.output p=DeletionSatSource.liveTarget p := ite_eq_right live
  rw [same]
  let covers := source.map (coreWitnesses p live)
  let core := (coreWitnesses p live).encode model
  have exactCovers : target.values.length=covers.values.length := exactCount.trans (List.length_map _).symm
  let pairs := DeletionSatDivision.marked p
  have dimensions := widths_size_lower (layout p width) pairs
    (width_lower (layout p width) mode pairs positive core (thin_pair p live width positive core)
      covers target exactCovers)
  have reference : DeletionFanLayout.reference (layout p width) pairs=fan (Tables p) :=
    DeletionSatPortOptimum.reference_eq p width
  rw [reference] at dimensions
  exact dimensions

end NPFormal.DeletionSatFanOptimum
