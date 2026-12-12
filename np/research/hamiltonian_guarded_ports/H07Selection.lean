import H07Complete

namespace NPFormal.H07Selection

open H07Complete SelectorSource SelectorSourceCycle SelectorRoster SelectorSuffix

theorem neighbor_count {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (anchor : Fin (k+1)) :
    (H07Frontend.neighbors (input edges).adjacent anchor).length = incidentCount anchor edges := by
  let actual := H07Frontend.neighbors (input edges).adjacent anchor
  let packed := (SelectorRoster.neighbors anchor edges).map (expand anchor)
  have loopless : (input edges).adjacent anchor anchor = false := by
    have absent : (anchor,anchor) ∉ edges := fun h => (Nat.lt_irrefl _) (ordered _ h)
    simp [input, undirectedArc, absent]
  have distinct : Function.Injective (expand anchor) := by
    intro u v equality
    have both :
        (⟨expand anchor u, expand_away anchor u⟩ : {x // x ≠ anchor}) =
        ⟨expand anchor v, expand_away anchor v⟩ := Subtype.ext equality
    simpa only [pack_expand] using congrArg (fun x : {x // x ≠ anchor} => pack anchor x.val x.property) both
  have rawUnique : actual.Nodup := (List.nodup_finRange (k+1)).filter _
  have packedUnique : packed.Nodup := ((List.nodup_finRange k).filter _).map _
    (fun _ _ apart same => apart (distinct same))
  have pack_in (v : Fin (k+1)) (present : v ∈ actual) : v ∈ packed := by
    have active := (H07Frontend.is_neighbor (input edges).adjacent anchor v).mp present
    have apart : v ≠ anchor := by
      intro same
      subst v
      simp [loopless] at active
    let pv := pack anchor v apart
    have labels : expand anchor pv = v := expand_pack _ _ _
    have neighbor : undirectedArc edges anchor (expand anchor pv) = true := by
      rw [labels]
      exact active
    exact List.mem_map.mpr ⟨pv, List.mem_filter.mpr ⟨List.mem_finRange pv, neighbor⟩, labels⟩
  have unpack_in (v : Fin (k+1)) (present : v ∈ packed) : v ∈ actual := by
    obtain ⟨pv, inside, rfl⟩ := List.mem_map.mp present
    exact (H07Frontend.is_neighbor (input edges).adjacent anchor _).mpr (List.mem_filter.mp inside).2
  have lengths := Nat.le_antisymm (rawUnique.length_le_of_subset pack_in)
    (packedUnique.length_le_of_subset unpack_in)
  have mapLength : packed.length = incidentCount anchor edges := by
    change (List.map (expand anchor) (SelectorRoster.neighbors anchor edges)).length = _
    rw [List.length_map, SelectorRoster.neighbors_size anchor edges unique ordered]
  exact lengths.trans mapLength

theorem chosen_key {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (other : Fin (k+1)) :
    incidentCount (chosenAnchor edges) edges < incidentCount other edges ∨
      (incidentCount (chosenAnchor edges) edges = incidentCount other edges ∧
        (chosenAnchor edges).val ≤ other.val) := by
  have minimum := H07Frontend.anchor_minimum (input edges).adjacent (show 0 < k+1 by omega) other
  have byDegree := (H07Frontend.key_order (input edges).adjacent (chosenAnchor edges) other).mp minimum
  simpa only [neighbor_count edges unique ordered] using byDegree

theorem low_delegates {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges) :
    H07Frontend.compile (input edges) = none := by
  have large : 3 ≤ (input edges).n := by change 3 ≤ k+1; omega
  have dense : 4 ≤ (H07Frontend.neighbors (input edges).adjacent (chosenAnchor edges)).length := by
    simpa only [neighbor_count edges unique ordered] using high
  unfold chosenAnchor at dense
  simp only [H07Frontend.compile, dite_eq_left large]
  split <;> try rfl
  all_goals
    rename_i shape
    have wrong := Nat.le_trans dense (Nat.le_of_eq (congrArg List.length shape))
    simp only [List.length_nil, List.length_cons] at wrong
    omega

theorem selected_target {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges) :
    target edges = selectorTarget edges (chosenAnchor edges) :=
  target_of_selector edges room (low_delegates edges unique ordered room high)

private theorem arcs_nodup {n : Nat} (a : Fin n → Fin n → Bool) :
    (HamiltonianBounds.arcs a).Nodup := by
  unfold HamiltonianBounds.arcs
  apply List.pairwise_flatMap.mpr
  constructor
  · intro u _
    exact ((List.nodup_finRange n).filter _).map _
      (fun _ _ apart same => apart (congrArg Prod.snd same))
  · apply (List.nodup_finRange n).imp
    intro u v apart x hx y hy same
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
    exact apart (congrArg Prod.fst same)

private theorem arc_mem {n : Nat} (a : Fin n → Fin n → Bool) (u v : Fin n) :
    (u,v) ∈ HamiltonianBounds.arcs a ↔ u ≠ v ∧ a u v = true := by
  constructor
  · intro inside
    obtain ⟨i,_,row⟩ := List.mem_flatMap.mp inside
    obtain ⟨j,valid,hit⟩ := List.mem_map.mp row
    cases hit
    simpa using (List.mem_filter.mp valid).2
  · intro active
    exact List.mem_flatMap.mpr ⟨u,List.mem_finRange u,List.mem_map.mpr
      ⟨v,List.mem_filter.mpr ⟨List.mem_finRange v,by simpa using active⟩,rfl⟩⟩

theorem selector_arc_count {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (anchor : Fin (k+1)) :
    (HamiltonianBounds.arcs (selectorTarget edges anchor).adjacent).length =
      (emitFromSource anchor edges).length := by
  let tape := emitFromSource anchor edges
  let adj := (selectorTarget edges anchor).adjacent
  have simple : ∀ e ∈ edges, e.1 ≠ e.2 := by
    intro e mem same
    exact (Nat.ne_of_lt (ordered e mem)) (congrArg Fin.val same)
  have noLoop := SelectorGraph.emit_loopless (pairAt anchor edges) (exteriorArcs anchor edges)
    (exterior_loopless anchor edges simple)
  have tapeUnique : tape.Nodup :=
    SelectorGraph.emit_nodup _ _ (exterior_nodup anchor edges unique ordered)
  let Labels := Fin (TargetOrder (pairTable anchor edges).length k)
  have take (e : Labels × Labels)
      (inside : e ∈ HamiltonianBounds.arcs adj) : e ∈ tape := by
    rcases e with ⟨u,v⟩
    exact of_decide_eq_true ((arc_mem adj u v).mp inside).2
  have returnArc (e : Labels × Labels)
      (inside : e ∈ tape) : e ∈ HamiltonianBounds.arcs adj := by
    rcases e with ⟨u,v⟩
    have active : adj u v = true := decide_eq_true inside
    refine (arc_mem adj u v).mpr ⟨?_,active⟩
    intro same
    subst v
    exact Bool.noConfusion ((noLoop u).symm.trans active)
  exact Nat.le_antisymm ((arcs_nodup adj).length_le_of_subset take)
    (tapeUnique.length_le_of_subset returnArc)

theorem selected_sizes {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges) :
    ((target edges).n, (HamiltonianBounds.arcs (target edges).adjacent).length) =
      SelectorSizes.size (k+1) edges.length (incidentCount (chosenAnchor edges) edges) := by
  rw [selected_target edges unique ordered room high, selector_arc_count edges unique ordered]
  exact SelectorSizes.emitter_size (chosenAnchor edges) edges unique ordered

theorem selected_minimum {k : Nat} (edges : List (Fin (k+1) × Fin (k+1)))
    (unique : edges.Nodup) (ordered : ∀ e ∈ edges, e.1.val < e.2.val)
    (room : 2 ≤ k) (high : 4 ≤ incidentCount (chosenAnchor edges) edges)
    (other : Fin (k+1)) :
    (target edges).n ≤ (selectorTarget edges other).n ∧
      (HamiltonianBounds.arcs (target edges).adjacent).length ≤
        (HamiltonianBounds.arcs (selectorTarget edges other).adjacent).length := by
  have least : incidentCount (chosenAnchor edges) edges ≤ incidentCount other edges := by
    rcases chosen_key edges unique ordered other with low | same
    · exact Nat.le_of_lt low
    · exact Nat.le_of_eq same.1
  rw [selected_target edges unique ordered room high, selector_arc_count edges unique ordered,
    selector_arc_count edges unique ordered]
  exact SelectorSizes.least_degree_minimum (chosenAnchor edges) other edges unique ordered high least

end NPFormal.H07Selection
