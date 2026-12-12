import SelectorSuffix

namespace NPFormal.SelectorPathPositions

open SelectorLabels SelectorTourPorts SelectorSuffix
open PermutationMatrix HamiltonianMatrix TraversalNeighbors

noncomputable abbrev terminalPosition {p k : Nat} (tour : Permutation (TargetOrder p k)) :
    Fin (TargetOrder p k) :=
  position tour (.connector (Fin.last p))

theorem entry_after_terminal {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {tour : Permutation (TargetOrder p k)} {chosen : Fin p}
    (split : TourSuffix pairs tour chosen) (short : 2 ≤ TargetOrder p k) :
    position tour (.port chosen false) = next (terminalPosition tour) := by
  apply tour.property.1
  have arrives : tour.val (previous (position tour (.port chosen false))) =
      tour.val (terminalPosition tour) := by simpa using split.live.1
  exact (previous_incidence short tour _ _ arrives).symm

theorem exit_before_root {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {tour : Permutation (TargetOrder p k)} {chosen : Fin p}
    (split : TourSuffix pairs tour chosen) (short : 2 ≤ TargetOrder p k)
    (rooted : tour.val (zero (TargetOrder p k) short) = label (.connector 0)) :
    position tour (.port chosen true) = last (TargetOrder p k) short := by
  have returnArc : tour.val (next (position tour (.port chosen true))) =
      tour.val (zero (TargetOrder p k) short) := split.live.2.2.2.trans rooted.symm
  have before := next_incidence short tour _ _ returnArc
  rw [← previous_zero short]
  exact tour.property.1 _ _ before.symm

private theorem next_index_of_growth {n : Nat} (j : Fin n) (grows : j.val < (next j).val) :
    (next j).val = j.val+1 := by
  change j.val < (j.val+1)%n at grows
  change (j.val+1)%n = j.val+1
  have bound := j.isLt
  by_cases inside : j.val+1 < n
  · exact Nat.mod_eq_of_lt inside
  · have atEnd : j.val+1=n := by omega
    rw [atEnd, Nat.mod_self] at grows
    omega

theorem entry_index {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {tour : Permutation (TargetOrder p k)} {chosen : Fin p}
    (split : TourSuffix pairs tour chosen) (short : 2 ≤ TargetOrder p k) :
    (position tour (.port chosen false)).val = (terminalPosition tour).val+1 := by
  have afterTerminal := (split.segment (position tour (.port chosen false))).mp
    (by simp [externalRegion])
  rw [entry_after_terminal split short] at afterTerminal ⊢
  exact next_index_of_growth _ afterTerminal

theorem exit_index {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {tour : Permutation (TargetOrder p k)} {chosen : Fin p}
    (split : TourSuffix pairs tour chosen) (short : 2 ≤ TargetOrder p k)
    (rooted : tour.val (zero (TargetOrder p k) short) = label (.connector 0)) :
    (position tour (.port chosen true)).val = TargetOrder p k-1 := by
  rw [exit_before_root split short rooted]
  rfl

/-- Drop the first and last vertices of the suffix to obtain exactly its
    exterior vertices. -/
theorem exterior_positions {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {tour : Permutation (TargetOrder p k)} {chosen : Fin p}
    (split : TourSuffix pairs tour chosen) (short : 2 ≤ TargetOrder p k)
    (rooted : tour.val (zero (TargetOrder p k) short) = label (.connector 0))
    (j : Fin (TargetOrder p k)) :
    (∃ x : Fin k, roleAt tour j = .exterior x) ↔
      (terminalPosition tour).val+2 ≤ j.val ∧ j.val+1 < TargetOrder p k := by
  have firstIndex := entry_index split short
  have lastIndex := exit_index split short rooted
  have inside := j.isLt
  constructor
  · rintro ⟨x,hit⟩
    have inSuffix := (split.segment j).mp (by simp [hit,externalRegion])
    change (terminalPosition tour).val < j.val at inSuffix
    have notPort (isExit : Bool) : j.val ≠ (position tour (.port chosen isExit)).val := by
      intro equality
      have atPort : j = position tour (.port chosen isExit) := Fin.ext equality
      rw [atPort, roleAt_position] at hit
      cases hit
    have afterEntry := notPort false
    have beforeExit := notPort true
    omega
  · rintro ⟨afterEntry,beforeExit⟩
    have past : (terminalPosition tour).val < j.val := by omega
    have inSuffix := (split.segment j).mpr past
    cases hit : roleAt tour j with
    | connector c => simp [hit,externalRegion] at inSuffix
    | row i s => simp [hit,externalRegion] at inSuffix
    | port i exit =>
      have selected : i=chosen := by simpa [hit,externalRegion] using inSuffix
      subst i
      have location : position tour (.port chosen exit) = j := by rw [← hit,position_roleAt]
      have values := congrArg Fin.val location
      cases exit <;> omega
    | exterior x => exact ⟨x,rfl⟩

private theorem fin_cardinality {a b : Nat} (f : Fin a → Fin b)
    (inj : Function.Injective f) (onto : Function.Surjective f) : a = b := by
  let coded := (List.finRange a).map f
  have unique : coded.Nodup :=
    (List.nodup_finRange _).map _ (fun _ _ distinct same => distinct (inj same))
  have complete (x : Fin b) : x ∈ coded := by
    obtain ⟨y,rfl⟩ := onto x
    exact List.mem_map.mpr ⟨y,List.mem_finRange y,rfl⟩
  have low := unique.length_le_of_subset (l₂:=List.finRange b) (fun x _ => List.mem_finRange x)
  have high := (List.nodup_finRange b).length_le_of_subset (l₂:=coded) (fun x _ => complete x)
  simpa only [coded,List.length_map,List.length_finRange] using Nat.le_antisymm low high

/-- In a rooted emitted tour the exterior vertices start at position 11*p. -/
theorem exterior_start {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {tour : Permutation (TargetOrder p k)} {chosen : Fin p}
    (split : TourSuffix pairs tour chosen) (short : 2 ≤ TargetOrder p k)
    (rooted : tour.val (zero (TargetOrder p k) short) = label (.connector 0)) :
    (terminalPosition tour).val+2 = 11*p := by
  let start := (terminalPosition tour).val+2
  let width := TargetOrder p k-(start+1)
  have inside (u : Fin k) : start ≤ (position tour (.exterior u)).val ∧
      (position tour (.exterior u)).val+1 < TargetOrder p k :=
    (exterior_positions split short rooted _).mp ⟨u,roleAt_position tour _⟩
  have room : start+1 ≤ TargetOrder p k := by
    have ext := inside (pairs chosen).1
    omega
  let rank := fun u : Fin k =>
    (⟨(position tour (.exterior u)).val-start,by
      have bounds := inside u
      dsimp [width]
      omega⟩ : Fin width)
  have inj : Function.Injective rank := by
    intro u v same
    have boundsU := inside u
    have boundsV := inside v
    have indices := congrArg Fin.val same
    change (position tour (.exterior u)).val-start = (position tour (.exterior v)).val-start at indices
    have eq : position tour (.exterior u) = position tour (.exterior v) := Fin.ext (by omega)
    exact Vertex.exterior.inj (by simpa only [roleAt_position] using congrArg (roleAt tour) eq)
  have onto : Function.Surjective rank := by
    intro r
    have rb := r.isLt
    change r.val < TargetOrder p k-(start+1) at rb
    let j : Fin (TargetOrder p k) := ⟨start+r.val,by omega⟩
    obtain ⟨u,hit⟩ := (exterior_positions split short rooted j).mpr
      (by change start ≤ start+r.val ∧ start+r.val+1 < TargetOrder p k; omega)
    have identifies : position tour (.exterior u) = j := by rw [← hit,position_roleAt]
    refine ⟨u,Fin.ext ?_⟩
    change (position tour (.exterior u)).val-start = r.val
    rw [identifies]
    change start+r.val-start = r.val
    omega
  have span := fin_cardinality rank inj onto
  change k=TargetOrder p k-(start+1) at span
  have total : TargetOrder p k=11*p+1+k := rfl
  change start=11*p
  omega

end NPFormal.SelectorPathPositions
