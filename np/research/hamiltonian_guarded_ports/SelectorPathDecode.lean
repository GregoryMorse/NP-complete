import SelectorPathPositions
import SelectorSource

namespace NPFormal.SelectorPathDecode

open SelectorLabels SelectorGraph SelectorIncidence SelectorSource
open SelectorTourPorts SelectorSuffix SelectorPathPositions
open PermutationMatrix HamiltonianMatrix TraversalNeighbors

/-- A path through all nonanchor vertices with the endpoints of its selected pair. -/
structure SourcePath {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) where
  chosen : Fin p
  order : Permutation k
  first_vertex : order.val (zero k room) = (pairs chosen).1
  last_vertex : order.val (last k room) = (pairs chosen).2
  consecutive : ∀ i j, j.val = i.val+1 → (order.val i,order.val j) ∈ outside

theorem sourcePath_ext {p k : Nat} {pairs : Fin p → Fin k × Fin k}
    {outside : List (Fin k × Fin k)} {room : 2 ≤ k} {a b : SourcePath pairs outside room}
    (pair : a.chosen=b.chosen) (order : a.order=b.order) : a=b := by
  cases a
  cases b
  cases pair
  cases order
  rfl

def exteriorAddress {p k : Nat} (i : Fin k) : Fin (TargetOrder p k) :=
  ⟨11*p+i.val, by have := i.isLt; change 11*p+i.val < 11*p+1+k; omega⟩

theorem exteriorAddress_injective {p k : Nat} : Function.Injective (@exteriorAddress p k) := by
  intro i j equality
  have values := congrArg Fin.val equality
  change 11*p+i.val = 11*p+j.val at values
  exact Fin.ext (by omega)

private theorem next_of_indices {n : Nat} {i j : Fin n} (order : i.val+1=j.val) :
    next i = j := by
  apply Fin.ext
  change (i.val+1)%n=j.val
  rw [order, Nat.mod_eq_of_lt j.isLt]

theorem emitted_tour_decodes {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (tour : Permutation (TargetOrder p k)) (walk : Traversal (adjacent pairs outside) tour.val)
    (rooted : tour.val (zero (TargetOrder p k) (by omega)) = label (.connector 0)) :
    ∃ path : SourcePath pairs outside room, TourSuffix pairs tour path.chosen ∧
      ∀ i, roleAt tour (exteriorAddress i) = .exterior (path.order.val i) := by
  have short : 2 ≤ TargetOrder p k := by omega
  obtain ⟨chosen,h⟩ := emitted_tour_suffix pairs outside large tour walk rooted
  have start := exterior_start h short rooted
  have exterior (i : Fin k) : ∃ v, roleAt tour (exteriorAddress i) = .exterior v := by
    apply (exterior_positions h short rooted (exteriorAddress i)).mpr
    rw [start]
    have bound := i.isLt
    change 11*p ≤ 11*p+i.val ∧ 11*p+i.val+1 < 11*p+1+k
    omega
  let read := fun i : Fin k => Classical.choose (exterior i)
  have read_spec (i : Fin k) : roleAt tour (exteriorAddress i) = .exterior (read i) :=
    Classical.choose_spec (exterior i)
  have inj : Function.Injective read := by
    intro i j same
    have roles : roleAt tour (exteriorAddress i) = roleAt tour (exteriorAddress j) :=
      (read_spec i).trans (same ▸ (read_spec j).symm)
    have addresses := congrArg (position tour) roles
    simp only [position_roleAt] at addresses
    exact exteriorAddress_injective addresses
  have onto : Function.Surjective read := by
    intro v
    let atV := position tour (.exterior v)
    have bounds := (exterior_positions h short rooted atV).mp ⟨v,roleAt_position tour _⟩
    rw [start] at bounds
    change 11*p ≤ atV.val ∧ atV.val+1 < 11*p+1+k at bounds
    let i : Fin k := ⟨atV.val-11*p,by omega⟩
    have place : exteriorAddress i = atV := Fin.ext (by change 11*p+(atV.val-11*p)=atV.val; omega)
    have found := read_spec i
    rw [place, roleAt_position] at found
    exact ⟨i,(Vertex.exterior.inj found).symm⟩
  let order : Permutation k := ⟨read,inj,onto⟩
  have firstVertex : order.val (zero k room) = (pairs chosen).1 := by
    have entryStep : next (position tour (.port chosen false)) = exteriorAddress (zero k room) := by
      apply next_of_indices
      have index := entry_index h short
      change (position tour (.port chosen false)).val+1=11*p+0
      omega
    have value : tour.val (exteriorAddress (zero k room)) = label (.exterior (pairs chosen).1) := by
      rw [← entryStep]
      exact h.live.2.1
    exact Vertex.exterior.inj ((read_spec _).symm.trans (role_of_val tour _ value))
  have lastVertex : order.val (last k room) = (pairs chosen).2 := by
    have exitStep : next (exteriorAddress (last k room)) = position tour (.port chosen true) := by
      apply next_of_indices
      have index := exit_index h short rooted
      change (position tour (.port chosen true)).val = 11*p+1+k-1 at index
      change 11*p+(k-1)+1=(position tour (.port chosen true)).val
      omega
    have before := congrArg (fun i => tour.val (previous i)) exitStep
    rw [previous_next short] at before
    exact Vertex.exterior.inj ((read_spec _).symm.trans
      (role_of_val tour _ (before.trans h.live.2.2.1)))
  have consecutive (i j : Fin k) (successive : j.val=i.val+1) :
      (order.val i,order.val j) ∈ outside := by
    have move : next (exteriorAddress i) = (exteriorAddress (p:=p) j) := by
      apply next_of_indices
      change 11*p+i.val+1=11*p+j.val
      omega
    have edge := walk (exteriorAddress i)
    rw [move, val_of_role tour _ (read_spec i), val_of_role tour _ (read_spec j)] at edge
    exact (exterior_adjacent pairs outside _ _).mp edge
  exact ⟨⟨chosen,order,firstVertex,lastVertex,consecutive⟩,h,read_spec⟩

abbrev RootedTarget {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (large : 3 ≤ TargetOrder p k) :=
  {tour : Permutation (TargetOrder p k) // Traversal (adjacent pairs outside) tour.val ∧
    tour.val (zero (TargetOrder p k) (by omega)) = label (.connector 0)}

noncomputable def decode {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (target : RootedTarget pairs outside large) : SourcePath pairs outside room :=
  Classical.choose (emitted_tour_decodes pairs outside room large target.val target.property.1 target.property.2)

theorem decode_spec {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (target : RootedTarget pairs outside large) :
    TourSuffix pairs target.val (decode pairs outside room large target).chosen ∧
      ∀ i, roleAt target.val (exteriorAddress i) =
        .exterior ((decode pairs outside room large target).order.val i) :=
  Classical.choose_spec (emitted_tour_decodes pairs outside room large target.val target.property.1 target.property.2)

/-- Read the selected pair directly from the first position of the suffix. -/
def projectEntry {p k : Nat} (read : Fin (TargetOrder p k) → Fin (TargetOrder p k)) :
    Option (Fin p) :=
  let j : Fin (TargetOrder p k) := ⟨11*p-1, by change 11*p-1 < 11*p+1+k; omega⟩
  match vertexAt (p:=p) (k:=k) (read j) with
  | .port i false => some i
  | _ => none

def projectExterior {p k : Nat} (read : Fin (TargetOrder p k) → Fin (TargetOrder p k))
    (i : Fin k) : Option (Fin k) :=
  match vertexAt (p:=p) (k:=k) (read (exteriorAddress i)) with
  | .exterior v => some v
  | _ => none

theorem projectEntry_decodes {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (target : RootedTarget pairs outside large) :
    projectEntry target.val.val = some (decode pairs outside room large target).chosen := by
  let chosen := (decode pairs outside room large target).chosen
  have split := (decode_spec pairs outside room large target).1
  have short : 2 ≤ TargetOrder p k := by omega
  have entry := entry_index split short
  have exterior := exterior_start split short target.property.2
  let j : Fin (TargetOrder p k) := ⟨11*p-1, by change 11*p-1 < 11*p+1+k; omega⟩
  have address : j = position target.val (.port chosen false) := by
    apply Fin.ext
    change 11*p-1 = (position target.val (.port chosen false)).val
    change (position target.val (.port chosen false)).val = (terminalPosition target.val).val+1 at entry
    omega
  change (match roleAt target.val j with | .port i false => some i | _ => none) = some chosen
  rw [address,roleAt_position]

theorem projectExterior_decodes {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (target : RootedTarget pairs outside large) (i : Fin k) :
    projectExterior target.val.val i = some ((decode pairs outside room large target).order.val i) := by
  change (match roleAt target.val (exteriorAddress i) with
    | .exterior v => some v | _ => none) = _
  rw [(decode_spec pairs outside room large target).2 i]

theorem decoded_source_edges {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1)))
    (room : 2 ≤ k) (large : 3 ≤ TargetOrder p k)
    (target : RootedTarget pairs (exteriorArcs anchor edges) large) (i j : Fin k)
    (successor : j.val = i.val+1) :
    let path := decode pairs (exteriorArcs anchor edges) room large target
    (expand anchor (path.order.val i), expand anchor (path.order.val j)) ∈ edges ∨
      (expand anchor (path.order.val j), expand anchor (path.order.val i)) ∈ edges :=
  (exterior_mem anchor edges _ _).mp ((decode pairs (exteriorArcs anchor edges) room large target).consecutive i j successor)

end NPFormal.SelectorPathDecode
