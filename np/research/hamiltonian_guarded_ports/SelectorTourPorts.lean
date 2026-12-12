import SelectorShapes
import SelectorTraversal

namespace NPFormal.SelectorTourPorts

open SelectorLabels SelectorGraph SelectorIncidence SelectorShapes
open PermutationMatrix HamiltonianMatrix TraversalNeighbors GuardedRowIncidence RowOrientation SelectorTraversal

noncomputable def position {p k : Nat} (tour : Permutation (11*p+1+k)) (v : Vertex p k) :
    Fin (11*p+1+k) :=
  Classical.choose (tour.property.2 (label v))

@[simp] theorem position_label {p k : Nat} (tour : Permutation (11*p+1+k)) (v : Vertex p k) :
    tour.val (position tour v) = label v :=
  Classical.choose_spec (tour.property.2 (label v))

private theorem first_endpoint_contact {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ 11*p+1+k)
    (tour : Permutation (11*p+1+k)) (walk : Traversal (adjacent pairs outside) tour.val) (i : Fin p) :
    tour.val (previous (position tour (.row i 1))) = rowLabel i 0 ∨
      tour.val (next (position tour (.row i 1))) = rowLabel i 0 := by
  let r := fun s => position tour (.row i s)
  have different : r 0 ≠ r 7 := by
    intro same
    have equality := congrArg tour.val same
    exact rowLabel_ne i (by decide : (0 : Fin 8) ≠ 7) (by simpa [r] using equality)
  have contact := row_endpoint large (adjacent pairs outside) tour walk (r 0) (r 7) different
    (rowLabel i 1) (rowLabel i 6) (label (.connector i.castSucc)) (label (.connector i.succ))
    (fun u arc => by
      have mem := (row_inputs pairs outside i 0 u).mp (by simpa [r] using arc)
      change u ∈ [rowLabel i 1,label (.connector i.castSucc)] at mem
      simpa using mem)
    (fun v arc => by
      have mem := (row_outputs pairs outside i 0 v).mp (by simpa [r] using arc)
      change v ∈ [rowLabel i 1,label (.connector i.succ)] at mem
      simpa using mem)
    (fun u arc => by
      have mem := (row_inputs pairs outside i 7 u).mp (by simpa [r] using arc)
      change u ∈ [rowLabel i 6,label (.connector i.castSucc)] at mem
      simpa using mem)
    (fun v arc => by
      have mem := (row_outputs pairs outside i 7 v).mp (by simpa [r] using arc)
      change v ∈ [rowLabel i 6,label (.connector i.succ)] at mem
      simpa using mem)
  have short : 2 ≤ 11*p+1+k := by omega
  rcases contact with back | front
  · have atPort : tour.val (previous (r 0)) = tour.val (r 1) := by simpa [r] using back
    exact Or.inr (by simpa [r] using previous_incidence short tour (r 0) (r 1) atPort)
  · have atPort : tour.val (next (r 0)) = tour.val (r 1) := by simpa [r] using front
    exact Or.inl (by simpa [r] using next_incidence short tour (r 0) (r 1) atPort)

private theorem guard_contact {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ 11*p+1+k)
    (tour : Permutation (11*p+1+k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (i : Fin p) (guard port other : Fin 8)
    (shape : rowNeighborhoods (k:=k) i guard = ([.row i port,.row i other],[.row i port,.row i other])) :
    tour.val (previous (position tour (.row i port))) = rowLabel i guard ∨
      tour.val (next (position tour (.row i port))) = rowLabel i guard := by
  let g := position tour (.row i guard)
  let r := position tour (.row i port)
  have forced := guarded_neighbor large (adjacent pairs outside) tour walk g r (rowLabel i other)
    (fun u arc => by
      have mem := (row_inputs pairs outside i guard u).mp (by simpa [g] using arc)
      simpa [shape,r] using mem)
    (fun v arc => by
      have mem := (row_outputs pairs outside i guard v).mp (by simpa [g] using arc)
      simpa [shape,r] using mem)
  simpa [g,r] using forced

def LivePorts {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (tour : Permutation (11*p+1+k)) (i : Fin p) : Prop :=
  tour.val (previous (position tour (.port i false))) = label (.connector (Fin.last p)) ∧
  tour.val (next (position tour (.port i false))) = label (.exterior (pairs i).1) ∧
  tour.val (previous (position tour (.port i true))) = label (.exterior (pairs i).2) ∧
  tour.val (next (position tour (.port i true))) = label (.connector 0)

def ClosedPorts {p k : Nat} (tour : Permutation (11*p+1+k)) (i : Fin p) : Prop :=
  tour.val (previous (position tour (.port i false))) = rowLabel i 2 ∧
  tour.val (next (position tour (.port i false))) = rowLabel i 1 ∧
  tour.val (previous (position tour (.port i true))) = rowLabel i 5 ∧
  tour.val (next (position tour (.port i true))) = rowLabel i 4

def NegativeDirection {p k : Nat} (tour : Permutation (11*p+1+k))
    (i : Fin p) (bit : Bool) : Prop :=
  let r := fun j => position tour (.row i j)
  BoundaryArcs tour (r 3) (r 0) (r 2) (r 1) bit ∧
    BoundaryArcs tour (r 6) (r 3) (r 5) (r 4) bit

/-- In the emitted graph the two negative occurrences agree on their
    direction and both ports have the usage determined by that direction. -/
theorem row_ports_with_direction {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ 11*p+1+k)
    (tour : Permutation (11*p+1+k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (i : Fin p) : ∃ bit : Bool, NegativeDirection tour i bit ∧
      (if bit then ClosedPorts tour i else LivePorts pairs tour i) := by
  let a := adjacent pairs outside
  let r := fun s => position tour (.row i s)
  let enter := position tour (.port i false)
  let leave := position tour (.port i true)
  have eShape : OccurrenceShape a (tour.val (r 2)) (tour.val (r 1))
      (tour.val (r 3)) (tour.val (r 0)) (tour.val enter) := by
    simpa [r,enter] using entry_occurrence pairs outside i
  have xShape : OccurrenceShape a (tour.val (r 5)) (tour.val (r 4))
      (tour.val (r 6)) (tour.val (r 3)) (tour.val leave) := by
    simpa [r,leave] using exit_occurrence pairs outside i
  have atEntryInput := guard_contact pairs outside large tour walk i 3 2 4 rfl
  have atEntryOutput := first_endpoint_contact pairs outside large tour walk i
  have atExitInput := guard_contact pairs outside large tour walk i 6 5 7 rfl
  have swap : rowNeighborhoods (k:=k) i 3 = ([.row i 2,.row i 4],[.row i 2,.row i 4]) := rfl
  have atExitOutput : tour.val (previous (r 4)) = tour.val (r 3) ∨
      tour.val (next (r 4)) = tour.val (r 3) := by
    have firstIn : ∀ u, a u (tour.val (r 3)) = true → u = tour.val (r 4) ∨ u = rowLabel i 2 := by
      intro u edge
      have seen := (row_inputs pairs outside i 3 u).mp (by simpa [r] using edge)
      simpa [swap,r,or_comm] using seen
    have firstOut : ∀ u, a (tour.val (r 3)) u = true → u = tour.val (r 4) ∨ u = rowLabel i 2 := by
      intro u edge
      have seen := (row_outputs pairs outside i 3 u).mp (by simpa [r] using edge)
      simpa [swap,r,or_comm] using seen
    exact guarded_neighbor large a tour walk (r 3) (r 4) (rowLabel i 2) firstIn firstOut
  obtain ⟨entryBit, entryBoundary⟩ := occurrence_boundary large a tour walk
    (r 2) (r 1) (r 3) (r 0) (tour.val enter) eShape
    (by simpa [r] using atEntryInput) (by simpa [r] using atEntryOutput)
  obtain ⟨exitBit, exitBoundary⟩ := occurrence_boundary large a tour walk
    (r 5) (r 4) (r 6) (r 3) (tour.val leave) xShape
    (by simpa [r] using atExitInput) atExitOutput
  have agree := shared_guard_agrees tour (r 6) (r 3) (r 0) (r 5) (r 4) (r 2) (r 1)
    exitBit entryBit (by simpa [r] using rowLabel_ne (k:=k) i (s:=4) (t:=2) (by decide))
    exitBoundary entryBoundary
  have entryMode := unary_port_routes large a tour walk (r 2) (r 1) (r 3) (r 0) enter
    (label (.connector (Fin.last p))) (label (.exterior (pairs i).1)) eShape entryBit entryBoundary
    (by simpa [r] using entry_mandatory pairs outside i)
    (fun u edge => by
      have mem := (incoming_labels pairs outside i u (.port i false) rfl).mp (by simpa [enter] using edge)
      simpa [(entry_local_neighbors pairs i).1,r] using mem)
    (fun v edge => by
      have mem := (outgoing_labels pairs outside i (.port i false) v rfl).mp (by simpa [enter] using edge)
      simpa [(entry_local_neighbors pairs i).2,r] using mem)
  have exitMode := unary_port_routes large a tour walk (r 5) (r 4) (r 6) (r 3) leave
    (label (.exterior (pairs i).2)) (label (.connector 0)) xShape exitBit exitBoundary
    (by simpa [r] using exit_mandatory pairs outside i)
    (fun u edge => by
      have mem := (incoming_labels pairs outside i u (.port i true) rfl).mp (by simpa [leave] using edge)
      simpa [(exit_local_neighbors pairs i).1,r] using mem)
    (fun v edge => by
      have mem := (outgoing_labels pairs outside i (.port i true) v rfl).mp (by simpa [leave] using edge)
      simpa [(exit_local_neighbors pairs i).2,r] using mem)
  rw [agree] at exitMode exitBoundary
  refine ⟨entryBit,⟨entryBoundary,exitBoundary⟩,?_⟩
  cases entryBit
  · exact ⟨entryMode.1,entryMode.2,exitMode.1,exitMode.2⟩
  · exact ⟨by simpa [r] using entryMode.1, by simpa [r] using entryMode.2,
      by simpa [r] using exitMode.1, by simpa [r] using exitMode.2⟩

theorem row_ports {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ 11*p+1+k)
    (tour : Permutation (11*p+1+k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (i : Fin p) : ClosedPorts tour i ∨ LivePorts pairs tour i := by
  obtain ⟨bit,_,ports⟩ := row_ports_with_direction pairs outside large tour walk i
  cases bit
  · exact Or.inr ports
  · exact Or.inl ports

theorem emitted_tour_selects_one_pair {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ 11*p+1+k)
    (tour : Permutation (11*p+1+k)) (walk : Traversal (adjacent pairs outside) tour.val) :
    ∃ i : Fin p, LivePorts pairs tour i ∧ ∀ j : Fin p, j ≠ i → ClosedPorts tour j := by
  let terminal := position tour (.connector (Fin.last p))
  let entry := fun i : Fin p => position tour (.port i false)
  let selected := fun i : Fin p => decide (tour.val (previous (entry i)) = tour.val terminal)
  have distinct : Function.Injective entry := by
    intro i j same
    have eq := congrArg tour.val same
    have ports : label (.port (k:=k) i false) = label (.port j false) := by simpa [entry] using eq
    exact (Vertex.port.inj (label_injective ports)).1
  have outgoing : ∃ i, tour.val (next terminal) = tour.val (entry i) := by
    let x := tour.val (next terminal)
    let v := vertexAt x
    have seen : adjacent pairs outside (label (.connector (Fin.last p))) (label v) = true := by
      simpa [v,x,terminal,label_vertexAt] using walk terminal
    rcases (connector_out pairs outside (Fin.last p) v).mp seen with row | port
    · obtain ⟨i,atLast,_⟩ := row
      have eq := congrArg Fin.val atLast
      change p = i.val at eq
      have := i.isLt
      omega
    · obtain ⟨_,i,hit⟩ := port
      refine ⟨i,?_⟩
      change x = tour.val (entry i)
      rw [← label_vertexAt x]
      change label v = tour.val (entry i)
      simp [hit,entry]
  have short : 2 ≤ 11*p+1+k := by omega
  have openIff (i : Fin p) : selected i = true ↔ LivePorts pairs tour i := by
    rcases row_ports pairs outside large tour walk i with closed | live
    · have label_diff : rowLabel (k:=k) i 2 ≠ label (.connector (Fin.last p)) :=
        fun eq => nomatch (label_injective eq)
      constructor
      · intro choose
        have linked : tour.val (previous (entry i)) = tour.val terminal := by
          simpa [selected] using choose
        exact (label_diff (by simpa [terminal] using closed.1.symm.trans linked)).elim
      · intro openMode
        exact (label_diff (closed.1.symm.trans openMode.1)).elim
    · exact ⟨fun _ => live, fun _ => by simpa [selected,terminal,entry] using live.1⟩
  obtain ⟨i, chosen, unique⟩ := terminal_enforces_one_choice short tour terminal entry selected
    distinct outgoing (fun j => by simp [selected])
  refine ⟨i,(openIff i).mp chosen,?_⟩
  intro j different
  rcases row_ports pairs outside large tour walk j with closed | live
  · exact closed
  · exact (different (unique j ((openIff j).mpr live))).elim

end NPFormal.SelectorTourPorts
