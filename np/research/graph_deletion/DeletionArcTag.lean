import DeletionPorts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionArcTag
open TightCoverBudget DeletionPorts

abbrev pair := DeletionFan.oneCopyEdge

def edgeIndex : Fin pair.edges.length := ⟨0,by decide⟩

/-- The slot order is the two designated arcs followed by the two outgoing
    connectors, with the same endpoint order in each pair. -/
def cutArc (slot : Fin 4) : Arc pair :=
  let (side,tag) := arcCutBits slot
  if tag then .direct (edgeIndex,side) else .internal (if side then 1 else 0)

def cutSlot : Arc pair → Fin 4
  | .internal v => arcCut (decide (v.val=1)) false
  | .direct side => arcCut side.2 true
  | .first path | .last path => Fin.elim0 path.2

theorem cut_slot_arc : ∀ slot : Fin 4,cutSlot (cutArc slot)=slot := by decide

theorem cut_arc_slot (a : Arc pair) : cutArc (cutSlot a)=a := by
  cases a with
  | internal v =>
    have bound := v.isLt
    have sides : v.val=0 ∨ v.val=1 := by omega
    rcases sides with h | h
    · have value : v=0 := Fin.ext h
      subst v
      rfl
    · have value : v=1 := Fin.ext h
      subst v
      rfl
  | direct side =>
    obtain ⟨e,rev⟩ := side
    have bound : e.val<1 := e.isLt
    have edge : e=edgeIndex := by
      apply Fin.ext
      change e.val=0
      omega
    subst e
    cases rev <;> rfl
  | first path => exact Fin.elim0 path.2
  | last path => exact Fin.elim0 path.2

def singleCut (slot : Fin 4) (a : Arc pair) : Bool := decide (cutSlot a=slot)

def cyclePosition : Vertex pair → Nat
  | .entry v => 2*v.val
  | .exit v => 2*v.val+1
  | .detour path => Fin.elim0 path.2

def heightAfter (cut : Fin 4) (v : Vertex pair) : Nat :=
  (cyclePosition v+3-cyclePosition (start (cutArc cut)))%4

theorem remaining_arc_increases : ∀ cut slot : Fin 4,slot≠cut →
    heightAfter cut (start (cutArc slot))<heightAfter cut (finish (cutArc slot)) := by decide

def removedSlots (w : Arc pair → Bool) : List (Fin 4) :=
  (List.finRange 4).filter (fun i => w (cutArc i))

theorem physical_slots : (List.finRange 4).map cutArc=emittedArcs pair := rfl

theorem removed_slot_count (w : Arc pair → Bool) :
    (removedSlots w).length=selectedCount (coreMask w)+(deletedAux pair w).length := by
  have counted := congrArg (fun xs : List (Arc pair) => (xs.filter w).length) physical_slots
  change (removedSlots w).length=((List.finRange 2).filter (fun v => w (.internal v))).length+
    (deletedAux pair w).length
  simpa only [emittedArcs,List.filter_append,List.filter_map,List.length_append,List.length_map,
    Function.comp_def,removedSlots,selectedCount,coreMask,deletedAux] using counted

theorem singleton_inventory : ∀ slot : Fin 4,removedSlots (singleCut slot)=[slot] := by decide

theorem single_cut_accepted (slot : Fin 4) : accepts pair 1 (singleCut slot) := by
  constructor
  · apply ranked_DAG pair (singleCut slot) (heightAfter slot)
    intro a kept
    have different : cutSlot a≠slot := by simpa [singleCut] using kept
    have increase := remaining_arc_increases slot (cutSlot a) different
    simpa only [cut_arc_slot] using increase
  · rw [← removed_slot_count,singleton_inventory]
    exact Nat.le_refl _

theorem one_cut_required (w : Arc pair → Bool) (accepted : accepts pair 1 w) : ∃ i,w=singleCut i := by
  have capped : (removedSlots w).length≤1 := by rw [removed_slot_count]; exact accepted.2
  have positive : 0<(removedSlots w).length := by
    apply Nat.pos_of_ne_zero
    intro empty
    have none (i : Fin 4) : w (cutArc i)=false := by
      cases h : w (cutArc i)
      · rfl
      · have member : i∈removedSlots w := List.mem_filter.mpr ⟨List.mem_finRange _,h⟩
        have pos := List.length_pos_of_mem member
        omega
    have left : w (.direct (edgeIndex,false))=false := none 2
    have right : w (.direct (edgeIndex,true))=false := none 3
    exact uncovered_cycle pair w edgeIndex (none 0) (none 1) (by simp [hasPath,left])
      (by simp [hasPath,right]) accepted.1
  obtain ⟨slot,only⟩ := List.length_eq_one_iff.mp (show (removedSlots w).length=1 by omega)
  refine ⟨slot,?_⟩
  funext a
  apply Bool.eq_iff_iff.mpr
  have seen : cutSlot a∈removedSlots w ↔ w a=true := by simp [removedSlots,cut_arc_slot]
  simpa [only,singleCut] using seen.symm

def encode (side tag : Bool) : Arc pair → Bool := singleCut (arcCut side tag)

def decode (w : Arc pair → Bool) : Bool × Bool := arcCutBits ((removedSlots w).headD 0)

theorem tag_accepted (side tag : Bool) : accepts pair 1 (encode side tag) := single_cut_accepted _

theorem decode_encode (side tag : Bool) : decode (encode side tag)=(side,tag) := by
  simp [decode,encode,singleton_inventory,arc_cut_decode]

theorem encode_decode (w : Arc pair → Bool) (valid : accepts pair 1 w) :
    encode (decode w).1 (decode w).2=w := by
  obtain ⟨i,rfl⟩ := one_cut_required w valid
  simp [encode,decode,singleton_inventory,arc_cut_encode]

theorem alternate_cut_extra_witness : accepts pair 1 (encode false true) ∧
    ¬covers pair.edges (coreMask (encode false true)) := by
  refine ⟨tag_accepted _ _,?_⟩
  intro good
  have row := good (0,1) (by simp [DeletionFan.oneCopyEdge])
  exact (show ¬(coreMask (encode false true) 0 || coreMask (encode false true) 1)=true by decide) row

end NPFormal.DeletionArcTag
