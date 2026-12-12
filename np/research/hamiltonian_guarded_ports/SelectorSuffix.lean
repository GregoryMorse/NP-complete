import SelectorExterior
import SelectorTourPorts

namespace NPFormal.SelectorSuffix

open SelectorLabels SelectorGraph SelectorExterior SelectorShapes SelectorTourPorts SelectorTraversal
open PermutationMatrix HamiltonianMatrix TraversalNeighbors

abbrev TargetOrder (p k : Nat) := 11*p+1+k

def roleAt {p k : Nat} (tour : Permutation (TargetOrder p k)) (j : Fin (TargetOrder p k)) :
    Vertex p k :=
  vertexAt (tour.val j)

@[simp] theorem label_roleAt {p k : Nat} (tour : Permutation (TargetOrder p k))
    (j : Fin (TargetOrder p k)) : label (roleAt tour j) = tour.val j :=
  label_vertexAt _

@[simp] theorem roleAt_position {p k : Nat} (tour : Permutation (TargetOrder p k))
    (v : Vertex p k) : roleAt tour (position tour v) = v := by
  simp [roleAt,vertexAt_label]

@[simp] theorem position_roleAt {p k : Nat} (tour : Permutation (TargetOrder p k))
    (j : Fin (TargetOrder p k)) : position tour (roleAt tour j) = j :=
  tour.property.1 _ _ (by simp)

theorem role_of_val {p k : Nat} (tour : Permutation (TargetOrder p k)) (j : Fin (TargetOrder p k))
    {v : Vertex p k} (atVertex : tour.val j = label v) : roleAt tour j = v :=
  label_injective ((label_roleAt tour j).trans atVertex)

theorem val_of_role {p k : Nat} (tour : Permutation (TargetOrder p k)) (j : Fin (TargetOrder p k))
    {v : Vertex p k} (atVertex : roleAt tour j = v) : tour.val j = label v :=
  (label_roleAt tour j).symm.trans (congrArg label atVertex)

def externalRegion {p k : Nat} (chosen : Fin p) : Vertex p k → Bool
  | .exterior _ => true
  | .port i _ => decide (i = chosen)
  | _ => false

private theorem role_edge {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (tour : Permutation (TargetOrder p k))
    (walk : Traversal (adjacent pairs outside) tour.val) (j : Fin (TargetOrder p k)) :
    adjacent pairs outside (label (roleAt tour j)) (label (roleAt tour (next j))) = true := by
  simpa only [label_roleAt] using walk j

private theorem predecessor_at_next {p k : Nat} (short : 2 ≤ TargetOrder p k)
    (tour : Permutation (TargetOrder p k)) (j : Fin (TargetOrder p k)) {v : Vertex p k}
    (atVertex : roleAt tour (next j) = v) :
    tour.val j = tour.val (previous (position tour v)) := by
  rw [← atVertex, position_roleAt, previous_next short]

private theorem enters_after_terminal {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (short : 2 ≤ TargetOrder p k)
    (tour : Permutation (TargetOrder p k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (chosen : Fin p) (live : LivePorts pairs tour chosen)
    (closed : ∀ i, i ≠ chosen → ClosedPorts tour i) (j : Fin (TargetOrder p k))
    (before : externalRegion chosen (roleAt tour j) = false)
    (after : externalRegion chosen (roleAt tour (next j)) = true) :
    j = position tour (.connector (Fin.last p)) := by
  cases atNext : roleAt tour (next j) with
  | connector c => simp [atNext,externalRegion] at after
  | row i s => simp [atNext,externalRegion] at after
  | port i exit =>
    have picked : i = chosen := by simpa [atNext,externalRegion] using after
    subst i
    have previousValue := predecessor_at_next short tour j atNext
    cases exit
    · apply tour.property.1
      rw [previousValue, live.1, position_label]
    · have starts : roleAt tour j = .exterior (pairs chosen).2 :=
        role_of_val tour j (previousValue.trans live.2.2.1)
      simp [starts,externalRegion] at before
  | exterior v =>
    have reaches : adjacent pairs outside (label (roleAt tour j)) (label (.exterior v)) = true := by
      rw [← atNext]
      exact role_edge pairs outside tour walk j
    rcases (exterior_in pairs outside (roleAt tour j) v).mp reaches with fromOutside | fromPort
    · obtain ⟨u,origin,_⟩ := fromOutside
      simp [origin,externalRegion] at before
    · obtain ⟨i,origin,_⟩ := fromPort
      have notChosen : i ≠ chosen := by
        intro same
        simp [origin,externalRegion,same] at before
      have atEntry : position tour (.port i false) = j := by rw [← origin, position_roleAt]
      have internal : tour.val (next j) = rowLabel i 1 := by
        rw [← atEntry]
        exact (closed i notChosen).2.1
      exact nomatch (label_injective ((val_of_role tour (next j) atNext).symm.trans internal))

private theorem leaves_into_root {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (short : 2 ≤ TargetOrder p k)
    (tour : Permutation (TargetOrder p k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (rooted : tour.val (zero (TargetOrder p k) short) = label (.connector 0))
    (chosen : Fin p) (live : LivePorts pairs tour chosen)
    (closed : ∀ i, i ≠ chosen → ClosedPorts tour i) (j : Fin (TargetOrder p k))
    (before : externalRegion chosen (roleAt tour j) = true)
    (after : externalRegion chosen (roleAt tour (next j)) = false) :
    (next j).val = 0 := by
  cases atCurrent : roleAt tour j with
  | connector c => simp [atCurrent,externalRegion] at before
  | row i s => simp [atCurrent,externalRegion] at before
  | port i exit =>
    have picked : i = chosen := by simpa [atCurrent,externalRegion] using before
    subst i
    have atSpoke : position tour (.port chosen exit) = j := by rw [← atCurrent,position_roleAt]
    cases exit
    · have value : tour.val (next j) = label (.exterior (pairs chosen).1) := by
        rw [← atSpoke]
        exact live.2.1
      have ends := role_of_val tour (next j) value
      simp [ends,externalRegion] at after
    · have value : tour.val (next j) = tour.val (zero (TargetOrder p k) short) := by
        rw [← atSpoke, rooted]
        exact live.2.2.2
      exact congrArg Fin.val (tour.property.1 _ _ value)
  | exterior v =>
    have reaches : adjacent pairs outside (label (.exterior v)) (label (roleAt tour (next j))) = true := by
      rw [← atCurrent]
      exact role_edge pairs outside tour walk j
    rcases (exterior_out pairs outside v (roleAt tour (next j))).mp reaches with toOutside | toPort
    · obtain ⟨u,destination,_⟩ := toOutside
      simp [destination,externalRegion] at after
    · obtain ⟨i,destination,_⟩ := toPort
      have notChosen : i ≠ chosen := by
        intro same
        simp [destination,externalRegion,same] at after
      have previousValue := predecessor_at_next short tour j destination
      have accepted : tour.val j = rowLabel i 5 := previousValue.trans (closed i notChosen).2.2.1
      exact nomatch (label_injective ((val_of_role tour j atCurrent).symm.trans accepted))

structure TourSuffix {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (tour : Permutation (TargetOrder p k)) (chosen : Fin p) : Prop where
  live : LivePorts pairs tour chosen
  closed : ∀ i, i ≠ chosen → ClosedPorts tour i
  segment : ∀ j, externalRegion chosen (roleAt tour j) = true ↔
    (position tour (.connector (Fin.last p))).val < j.val

/-- All exterior vertices and the selected two ports occupy one suffix of
    the emitted rooted tour. The suffix starts immediately after the terminal. -/
theorem emitted_tour_suffix {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ TargetOrder p k)
    (tour : Permutation (TargetOrder p k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (rooted : tour.val (zero (TargetOrder p k) (by omega)) = label (.connector 0)) :
    ∃ chosen : Fin p, TourSuffix pairs tour chosen := by
  have short : 2 ≤ TargetOrder p k := by omega
  obtain ⟨chosen,live,closed⟩ := emitted_tour_selects_one_pair pairs outside large tour walk
  let terminal := position tour (.connector (Fin.last p))
  have starts : externalRegion chosen (roleAt tour (zero (TargetOrder p k) short)) = false := by
    rw [role_of_val tour _ rooted]
    rfl
  have arrival : tour.val (previous (position tour (.port chosen false))) = tour.val terminal := by
    simpa [terminal] using live.1
  have step := previous_incidence short tour (position tour (.port chosen false)) terminal arrival
  have entryAt : roleAt tour (next terminal) = .port chosen false :=
    role_of_val tour _ (by simpa only [position_label] using step)
  have enters : externalRegion chosen (roleAt tour (next terminal)) = true := by
    simp [entryAt,externalRegion]
  exact ⟨chosen,live,closed,rooted_suffix short
    (fun j => externalRegion chosen (roleAt tour j)) terminal starts enters
    (enters_after_terminal pairs outside short tour walk chosen live closed)
    (leaves_into_root pairs outside short tour walk rooted chosen live closed)⟩

end NPFormal.SelectorSuffix
