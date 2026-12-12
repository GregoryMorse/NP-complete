import SelectorGraph

namespace NPFormal.SelectorIncidence

open SelectorLabels SelectorGraph

private theorem role_in_pair {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p)
    (e : Arc p k) (mem : e ∈ pairArcs pairs i) (j : Fin p)
    (owns : vertexOwner e.1 = some j ∨ vertexOwner e.2 = some j) : j = i := by
  simp only [pairArcs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;>
    subst e <;> simpa [vertexOwner, eq_comm] using owns

theorem local_membership {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (e : Arc p k) (i : Fin p)
    (owns : vertexOwner e.1 = some i ∨ vertexOwner e.2 = some i) :
    e ∈ typedArcs pairs outside ↔ e ∈ pairArcs pairs i := by
  constructor
  · intro mem
    rcases List.mem_append.mp mem with rows | outer
    · obtain ⟨j, _, inRow⟩ := List.mem_flatMap.mp rows
      exact role_in_pair pairs j e inRow i owns ▸ inRow
    · obtain ⟨outerArc, _, rfl⟩ := List.mem_map.mp outer
      simp [exteriorArc, vertexOwner] at owns
  · intro mem
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,mem⟩)

def localInputs {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p) (v : Vertex p k) :
    List (Vertex p k) :=
  ((pairArcs pairs i).filter (fun a => decide (a.2 = v))).map Prod.fst

def localOutputs {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p) (u : Vertex p k) :
    List (Vertex p k) :=
  ((pairArcs pairs i).filter (fun a => decide (a.1 = u))).map Prod.snd

theorem incoming_local {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) (u v : Vertex p k)
    (owns : vertexOwner v = some i) :
    adjacent pairs outside (label u) (label v) = true ↔ u ∈ localInputs pairs i v := by
  rw [adjacent_roles, local_membership pairs outside (u,v) i (Or.inr owns)]
  simp only [localInputs, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro mem
    exact ⟨(u,v), ⟨mem,rfl⟩,rfl⟩
  · rintro ⟨⟨tail,head⟩, ⟨mem,atTo⟩, atFrom⟩
    have eq : (tail,head) = (u,v) := Prod.ext atFrom atTo
    exact eq ▸ mem

theorem outgoing_local {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) (u v : Vertex p k)
    (owns : vertexOwner u = some i) :
    adjacent pairs outside (label u) (label v) = true ↔ v ∈ localOutputs pairs i u := by
  rw [adjacent_roles, local_membership pairs outside (u,v) i (Or.inl owns)]
  simp only [localOutputs, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro mem
    exact ⟨(u,v), ⟨mem,rfl⟩,rfl⟩
  · rintro ⟨⟨tail,head⟩, ⟨mem,atFrom⟩, atTo⟩
    have eq : (tail,head) = (u,v) := Prod.ext atFrom atTo
    exact eq ▸ mem

theorem incoming_labels {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) (x : Fin (11*p+1+k)) (v : Vertex p k)
    (owns : vertexOwner v = some i) :
    adjacent pairs outside x (label v) = true ↔ x ∈ (localInputs pairs i v).map label := by
  let u := vertexAt x
  have position : label u = x := label_vertexAt x
  rw [← position, incoming_local pairs outside i u v owns]
  exact ⟨fun h => List.mem_map.mpr ⟨u,h,rfl⟩,
    fun h => by obtain ⟨z,mem,same⟩ := List.mem_map.mp h; exact label_injective same ▸ mem⟩

theorem outgoing_labels {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) (u : Vertex p k) (x : Fin (11*p+1+k))
    (owns : vertexOwner u = some i) :
    adjacent pairs outside (label u) x = true ↔ x ∈ (localOutputs pairs i u).map label := by
  let v := vertexAt x
  have position : label v = x := label_vertexAt x
  rw [← position, outgoing_local pairs outside i u v owns]
  exact ⟨fun h => List.mem_map.mpr ⟨v,h,rfl⟩,
    fun h => by obtain ⟨z,mem,same⟩ := List.mem_map.mp h; exact label_injective same ▸ mem⟩

/-- Incoming and outgoing roles for the eight positions of a negative pair row. -/
def rowNeighborhoods {p k : Nat} (i : Fin p) (s : Fin 8) :
    List (Vertex p k) × List (Vertex p k) :=
  let r := Vertex.row (k := k) i
  let entry := Vertex.port i false
  let exit := Vertex.port i true
  let before := Vertex.connector i.castSucc
  let after := Vertex.connector i.succ
  match s.val with
  | 0 => ([r 1,before],[r 1,after])
  | 1 => ([r 0,entry],[r 0,r 2])
  | 2 => ([r 1,r 3],[r 3,entry])
  | 3 => ([r 2,r 4],[r 2,r 4])
  | 4 => ([r 3,exit],[r 3,r 5])
  | 5 => ([r 4,r 6],[r 6,exit])
  | 6 => ([r 5,r 7],[r 5,r 7])
  | _ => ([r 6,before],[r 6,after])

theorem row_local_neighbors {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p) (s : Fin 8) :
    (localInputs pairs i (.row i s), localOutputs pairs i (.row i s)) = rowNeighborhoods i s := by
  have profiles : ∀ s : Fin 8, s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 := by decide
  rcases profiles s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [localInputs, localOutputs, pairArcs, rowNeighborhoods] <;> rfl

theorem entry_local_neighbors {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p) :
    localInputs pairs i (.port i false) = [.row i 2,.connector (Fin.last p)] ∧
    localOutputs pairs i (.port i false) = [.row i 1,.exterior (pairs i).1] := by
  simp [localInputs, localOutputs, pairArcs]

theorem exit_local_neighbors {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p) :
    localInputs pairs i (.port i true) = [.row i 5,.exterior (pairs i).2] ∧
    localOutputs pairs i (.port i true) = [.row i 4,.connector 0] := by
  simp [localInputs, localOutputs, pairArcs]

theorem connector_out {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (c : Fin (p+1)) (v : Vertex p k) :
    adjacent pairs outside (label (.connector c)) (label v) = true ↔
      (∃ i : Fin p, c = i.castSucc ∧ (v = .row i 0 ∨ v = .row i 7)) ∨
        (c = Fin.last p ∧ ∃ i : Fin p, v = .port i false) := by
  have shape (i : Fin p) : (.connector c,v) ∈ pairArcs pairs i ↔
      (c = i.castSucc ∧ (v = .row i 0 ∨ v = .row i 7)) ∨
        (c = Fin.last p ∧ v = .port i false) := by
    simp [pairArcs, and_or_left, or_assoc]
  rw [adjacent_roles]
  constructor
  · intro mem
    rcases List.mem_append.mp mem with internal | external
    · obtain ⟨i, _, inRow⟩ := List.mem_flatMap.mp internal
      rcases (shape i).mp inRow with row | port
      · exact Or.inl ⟨i,row⟩
      · exact Or.inr ⟨port.1,i,port.2⟩
    · obtain ⟨edge, _, same⟩ := List.mem_map.mp external
      exact nomatch (congrArg Prod.fst same)
  · rintro (⟨i,row⟩ | ⟨terminal,i,port⟩)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,(shape i).mpr (Or.inl row)⟩)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,(shape i).mpr (Or.inr ⟨terminal,port⟩)⟩)

theorem connector_in {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (c : Fin (p+1)) (u : Vertex p k) :
    adjacent pairs outside (label u) (label (.connector c)) = true ↔
      (∃ i : Fin p, c = i.succ ∧ (u = .row i 0 ∨ u = .row i 7)) ∨
        (c = 0 ∧ ∃ i : Fin p, u = .port i true) := by
  have shape (i : Fin p) : (u,.connector c) ∈ pairArcs pairs i ↔
      (c = i.succ ∧ (u = .row i 0 ∨ u = .row i 7)) ∨ (c = 0 ∧ u = .port i true) := by
    simp [pairArcs, and_or_left, or_assoc, and_comm]
  rw [adjacent_roles]
  constructor
  · intro mem
    rcases List.mem_append.mp mem with internal | external
    · obtain ⟨i, _, inRow⟩ := List.mem_flatMap.mp internal
      rcases (shape i).mp inRow with row | port
      · exact Or.inl ⟨i,row⟩
      · exact Or.inr ⟨port.1,i,port.2⟩
    · obtain ⟨edge, _, same⟩ := List.mem_map.mp external
      exact nomatch (congrArg Prod.snd same)
  · rintro (⟨i,row⟩ | ⟨root,i,port⟩)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,(shape i).mpr (Or.inl row)⟩)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,(shape i).mpr (Or.inr ⟨root,port⟩)⟩)

theorem exterior_adjacent {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (u v : Fin k) :
    adjacent pairs outside (label (.exterior u)) (label (.exterior v)) = true ↔ (u,v) ∈ outside := by
  rw [adjacent_roles]
  constructor
  · intro mem
    rcases List.mem_append.mp mem with internal | external
    · obtain ⟨i, _, inRow⟩ := List.mem_flatMap.mp internal
      have impossible := pairArcs_owner pairs i (.exterior u,.exterior v) inRow
      cases impossible
    · obtain ⟨e, inOutside, same⟩ := List.mem_map.mp external
      have ends : e = (u,v) := Prod.ext (Vertex.exterior.inj (congrArg Prod.fst same))
        (Vertex.exterior.inj (congrArg Prod.snd same))
      exact ends ▸ inOutside
  · intro mem
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(u,v),mem,rfl⟩)

end NPFormal.SelectorIncidence
