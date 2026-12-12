import SelectorSuffix

namespace NPFormal.SelectorRowSuccessors

open SelectorLabels SelectorGraph SelectorShapes SelectorTourPorts SelectorSuffix
open GuardedRowIncidence TourDecoding RowOrientation SelectorTraversal
open PermutationMatrix HamiltonianMatrix TraversalNeighbors

/-- The immediate successor of each of the eight physical row slots. -/
def rowNext {p k : Nat} (i : Fin p) (backward : Bool) (slot : Fin 8) : Vertex p k :=
  let r := Vertex.row (k:=k) i
  if backward then
    match slot.val with
    | 0 => .connector i.succ
    | 1 => r 0
    | 2 => .port i false
    | 3 => r 2
    | 4 => r 3
    | 5 => .port i true
    | 6 => r 5
    | _ => r 6
  else
    match slot.val with
    | 0 => r 1
    | 1 => r 2
    | 2 => r 3
    | 3 => r 4
    | 4 => r 5
    | 5 => r 6
    | 6 => r 7
    | _ => .connector i.succ

private theorem modes_disjoint {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {tour : Permutation (TargetOrder p k)} {i : Fin p}
    (closed : ClosedPorts tour i) (live : LivePorts pairs tour i) : False :=
  nomatch (label_injective (closed.1.symm.trans live.1))

theorem direction_of_selection {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ TargetOrder p k)
    (tour : Permutation (TargetOrder p k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (chosen : Fin p) (split : TourSuffix pairs tour chosen) (i : Fin p) :
    NegativeDirection tour i (decide (i≠chosen)) := by
  obtain ⟨bit,direction,ports⟩ := row_ports_with_direction pairs outside large tour walk i
  by_cases selected : i=chosen
  · subst i
    cases bit
    · simpa using direction
    · exact (modes_disjoint ports split.live).elim
  · cases bit
    · exact (modes_disjoint (split.closed i selected) ports).elim
    · simpa [selected] using direction

theorem row_successors {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ TargetOrder p k)
    (tour : Permutation (TargetOrder p k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (i : Fin p) (backward : Bool) (direction : NegativeDirection tour i backward) :
    tour.val (next (position tour (.connector i.castSucc))) =
        rowLabel i (if backward then 7 else 0) ∧
      ∀ slot, tour.val (next (position tour (.row i slot))) = label (rowNext i backward slot) := by
  let a := adjacent pairs outside
  let r := fun j => position tour (.row i j)
  let before := position tour (.connector i.castSucc)
  let after := label (.connector (k:=k) i.succ)
  let entry := position tour (.port i false)
  let exit := position tour (.port i true)
  have short : 2 ≤ TargetOrder p k := by omega
  have different : r 0 ≠ r 7 := by
    intro same
    exact rowLabel_ne (k:=k) i (by decide : (0 : Fin 8) ≠ 7)
      (by simpa [r] using congrArg tour.val same)
  have attachments := row_attaches large a tour walk (r 0) (r 7) different
    (rowLabel i 1) (rowLabel i 6) (label (.connector i.castSucc)) after
    (fun u arc => by
      have mem := (row_inputs pairs outside i 0 u).mp (by simpa [r] using arc)
      change u ∈ [rowLabel i 1,label (.connector i.castSucc)] at mem
      simpa using mem)
    (fun v arc => by
      have mem := (row_outputs pairs outside i 0 v).mp (by simpa [r] using arc)
      change v ∈ [rowLabel i 1,after] at mem
      simpa using mem)
    (fun u arc => by
      have mem := (row_inputs pairs outside i 7 u).mp (by simpa [r] using arc)
      change u ∈ [rowLabel i 6,label (.connector i.castSucc)] at mem
      simpa using mem)
    (fun v arc => by
      have mem := (row_outputs pairs outside i 7 v).mp (by simpa [r] using arc)
      change v ∈ [rowLabel i 6,after] at mem
      simpa using mem)
  have entrySteps := mandatory_successors large a tour walk (r 2) (r 1) (r 3) (r 0) entry
    (by simpa [r,entry] using entry_occurrence pairs outside i) backward direction.1
    (by simpa [r] using entry_mandatory pairs outside i)
  have exitSteps := mandatory_successors large a tour walk (r 5) (r 4) (r 6) (r 3) exit
    (by simpa [r,exit] using exit_occurrence pairs outside i) backward direction.2
    (by simpa [r] using exit_mandatory pairs outside i)
  have slots : ∀ s : Fin 8, s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by decide
  cases backward
  · have forward := attachments.resolve_right (fun reverse => by
      have r0 : tour.val (next (r 0)) = rowLabel i 1 := by simpa [r] using direction.1.2
      exact nomatch (label_injective (r0.symm.trans reverse.2.2.2)))
    have entered : tour.val (previous (r 0)) = tour.val before := by simpa [before] using forward.1
    have outgoing := previous_incidence short tour (r 0) before entered
    have r6 : tour.val (next (r 6)) = rowLabel i 7 := by
      have coming : tour.val (previous (r 6)) = rowLabel i 5 := by simpa [r] using direction.2.1
      have possible := (row_outputs pairs outside i 6 _).mp (by simpa [r] using walk (r 6))
      change tour.val (next (r 6)) ∈ [rowLabel i 5,rowLabel i 7] at possible
      have alternatives : tour.val (next (r 6)) = rowLabel i 5 ∨
          tour.val (next (r 6)) = rowLabel i 7 := by simpa using possible
      exact alternatives.resolve_left (fun same =>
        adjacent_vertices_distinct large tour (r 6) (same.trans coming.symm))
    refine ⟨by simpa [r,before] using outgoing,?_⟩
    intro slot
    rcases slots slot with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact forward.2.1
    · simpa [r,rowNext] using entrySteps.2
    · simpa [r,rowNext] using entrySteps.1
    · change tour.val (next (r 3)) = rowLabel i 4
      simpa [r,exit] using direction.2.2
    · change tour.val (next (r 4)) = rowLabel i 5
      simpa [r,exit] using exitSteps.2
    · change tour.val (next (r 5)) = rowLabel i 6
      simpa [r,exit] using exitSteps.1
    · exact r6
    · exact forward.2.2.2
  · have reverse := attachments.resolve_left (fun forward => by
      have r0 : tour.val (previous (r 0)) = rowLabel i 1 := by simpa [r] using direction.1.2
      exact nomatch (label_injective (r0.symm.trans forward.1)))
    have entered : tour.val (previous (r 7)) = tour.val before := by simpa [before] using reverse.1
    have outgoing := previous_incidence short tour (r 7) before entered
    refine ⟨by simpa [r,before] using outgoing,?_⟩
    intro slot
    rcases slots slot with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact reverse.2.2.2
    · simpa [r,rowNext] using entrySteps.2.2
    · simpa [r,entry,rowNext] using entrySteps.1
    · change tour.val (next (r 3)) = rowLabel i 2
      simpa [r,exit] using direction.1.1
    · change tour.val (next (r 4)) = rowLabel i 3
      simpa [r,exit] using exitSteps.2.2
    · change tour.val (next (r 5)) = portLabel i true
      simpa [r,exit] using exitSteps.1
    · change tour.val (next (r 6)) = rowLabel i 5
      simpa [r,exit] using direction.2.1
    · exact reverse.2.1

end NPFormal.SelectorRowSuccessors
