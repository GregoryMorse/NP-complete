import DeletionFanScanShape
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanScanInventory
open TightCoverBudget DeletionFan DeletionFanParser DeletionFanScan DeletionFanScanShape
open DeletionFanRaw (rawAdjacent Shape namedEdges)

def normalizeEdge {m : Nat} (e : Fin m × Fin m) : Fin m × Fin m :=
  if e.1 < e.2 then e else e.swap

private theorem normalized_cases {m : Nat} (e : Fin m × Fin m) :
    normalizeEdge e = e ∨ normalizeEdge e = e.swap := by
  unfold normalizeEdge
  split <;> simp

private theorem normalized_eq {m : Nat} {e f : Fin m × Fin m}
    (same : normalizeEdge e = normalizeEdge f) : e = f ∨ e = f.swap := by
  rcases normalized_cases e with h | h <;> rcases normalized_cases f with k | k <;> rw [h,k] at same
  · exact Or.inl same
  · exact Or.inr same
  · exact Or.inr (by simpa using congrArg Prod.swap same)
  · exact Or.inl (by simpa using congrArg Prod.swap same)

theorem normalized_member {m : Nat} (raw : Edges m)
    (ordered : ∀ e ∈ raw, e.1 < e.2) (e : Fin m × Fin m) :
    normalizeEdge e ∈ raw ↔ rawAdjacent raw e.1 e.2 := by
  unfold normalizeEdge
  split
  · rename_i forward
    refine ⟨Or.inl,?_⟩
    intro hit
    rcases hit with direct | swapped
    · exact direct
    · have backward := ordered _ swapped
      change e.2 < e.1 at backward
      omega
  · rename_i notForward
    exact ⟨Or.inr, fun h => h.elim (fun direct => False.elim (notForward (ordered e direct))) id⟩

private def emitSpokes {n : Nat} (p : Fan n) (s : Satellite p) : List (Vertex p × Vertex p) :=
  [(.inl (edge p s.1).1,.inr s),(.inl (edge p s.1).2,.inr s)]

private theorem spoke_slot {n : Nat} {p : Fan n} {s : Satellite p} {e : Vertex p × Vertex p}
    (h : e ∈ emitSpokes p s) : e.2 = .inr s := by
  simp only [emitSpokes,List.mem_cons,List.not_mem_nil,or_false] at h
  exact h.elim (congrArg Prod.snd) (congrArg Prod.snd)

theorem typed_edges_distinct {n : Nat} (p : Fan n) (simple : p.edges.Nodup) :
    (emittedEdges p).Nodup := by
  change ((p.edges.map (fun (e : Fin n × Fin n) => (Sum.inl e.1,Sum.inl e.2))) ++
    (satellites p).flatMap (emitSpokes p)).Nodup
  rw [List.nodup_append]
  refine ⟨simple.map _ ?_, ?_, ?_⟩
  · intro e f different same
    exact different (Prod.ext (Sum.inl.inj (congrArg Prod.fst same)) (Sum.inl.inj (congrArg Prod.snd same)))
  · have auxiliary : ((satellites p).map (fun s => (Sum.inr s : Vertex p))).Nodup :=
      (List.nodup_append.mp (DeletionFanCutTransport.vertices_nodup p)).2.1
    have satellitesDistinct : (satellites p).Nodup :=
      (List.pairwise_map.mp auxiliary).imp (fun h eq => h (congrArg Sum.inr eq))
    apply List.pairwise_flatMap.mpr
    constructor
    · intro s _
      have different := p.loopless (edge p s.1) (edge_member p s.1)
      simp [emitSpokes,different]
    · apply satellitesDistinct.imp
      intro s t different e he f hf same
      have left : e.2 = Sum.inr s := spoke_slot he
      have right : f.2 = Sum.inr t := spoke_slot hf
      exact different (Sum.inr.inj (left.symm.trans ((congrArg Prod.snd same).trans right)))
  · intro e fromCore f fromSpokes same
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp fromCore
    obtain ⟨s,_,member⟩ := List.mem_flatMap.mp fromSpokes
    have impossible := (congrArg Prod.snd same).trans (spoke_slot (s:=s) member)
    cases impossible

private def Forward {n : Nat} {p : Fan n} : Vertex p → Vertex p → Prop
  | .inl a, .inl b => a < b
  | .inl _, .inr _ => True
  | .inr _, _ => False

private theorem forward_asymm {n : Nat} {p : Fan n} {a b : Vertex p} (ab : Forward a b) : ¬ Forward b a := by
  cases a <;> cases b <;> simp [Forward] at ab ⊢ <;> omega

private theorem typed_forward {m : Nat} (raw : Edges m)
    (e : Vertex (proposedFan raw) × Vertex (proposedFan raw))
    (member : e ∈ emittedEdges (proposedFan raw)) : Forward e.1 e.2 := by
  rcases List.mem_append.mp member with core | spokes
  · obtain ⟨⟨a,b⟩,link,rfl⟩ := List.mem_map.mp core
    exact ((mem_base raw a b).mp link).1
  · obtain ⟨s,_,hit⟩ := List.mem_flatMap.mp spokes
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl <;> trivial

def normalizedEdges {m : Nat} (raw : Edges m) : Edges m :=
  (namedEdges (proposedFan raw) (names raw)).map normalizeEdge

theorem normalized_edges_distinct {m : Nat} (raw : Edges m) : (normalizedEdges raw).Nodup := by
  let tape := emittedEdges (proposedFan raw)
  have clean : tape.Nodup := typed_edges_distinct _ (base_nodup raw)
  have inject (a b : Vertex (proposedFan raw) × Vertex (proposedFan raw))
      (ha : a ∈ tape) (hb : b ∈ tape)
      (same : normalizeEdge (names raw a.1,names raw a.2) =
        normalizeEdge (names raw b.1,names raw b.2)) : a = b := by
    rcases normalized_eq same with same | swapped
    · exact Prod.ext (names_injective raw (congrArg Prod.fst same)) (names_injective raw (congrArg Prod.snd same))
    · have first : a.1 = b.2 := names_injective raw (congrArg Prod.fst swapped)
      have last : a.2 = b.1 := names_injective raw (congrArg Prod.snd swapped)
      have backwards := typed_forward raw a ha
      rw [first,last] at backwards
      exact False.elim (forward_asymm (typed_forward raw b hb) backwards)
  unfold normalizedEdges namedEdges
  rw [List.map_map]
  apply List.pairwise_map.mpr
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj order same
  exact (List.pairwise_iff_getElem.mp clean i j hi hj order)
    (inject _ _ (List.getElem_mem hi) (List.getElem_mem hj) same)

/-- Normalization in the undirected Python inventory check does not discard
    repeated spokes. Each canonical edge represents exactly one tape entry. -/
theorem inventories_iff {m : Nat} (raw : Edges m) (simple : raw.Nodup)
    (ordered : ∀ e ∈ raw, e.1 < e.2) : Shape (proposedFan raw) raw (names raw) ↔
      ((emittedVertices (proposedFan raw)).map (names raw)).Perm (List.finRange m) ∧
      (normalizedEdges raw).Perm raw := by
  constructor
  · intro shape
    constructor
    · apply (List.perm_ext_iff_of_nodup shape.distinct (List.nodup_finRange m)).mpr
      exact fun _ => ⟨fun _ => List.mem_finRange _,fun _ => shape.complete _⟩
    · apply (List.perm_ext_iff_of_nodup (normalized_edges_distinct raw) simple).mpr
      intro e
      constructor
      · intro hit
        obtain ⟨f,member,rfl⟩ := List.mem_map.mp hit
        exact (normalized_member raw ordered f).mpr (shape.soundEdges f member)
      · intro hit
        have forward := ordered e hit
        rcases shape.completeEdges e hit with direct | swapped
        · exact List.mem_map.mpr ⟨e,direct,by simp [normalizeEdge,forward]⟩
        · have backward : ¬e.2 < e.1 := by omega
          exact List.mem_map.mpr ⟨e.swap,swapped,by simp [normalizeEdge,backward]⟩
  · rintro ⟨vertices,_⟩
    have loopless (v : Fin m) : (v,v) ∉ raw := fun found => by
      have bad := ordered (v,v) found
      change v < v at bad
      omega
    apply (shape_iff raw loopless).mpr
    intro v outside
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (vertices.mem_iff.mpr (List.mem_finRange v))
    cases u with
    | inl i => rw [core_name raw i] at outside; contradiction
    | inr s => exact ⟨_,List.get_mem (base raw) s.1,satellite_name raw s⟩

theorem raw_sizes {m : Nat} (raw : Edges m) (simple : raw.Nodup)
    (ordered : ∀ e ∈ raw, e.1 < e.2) (shape : Shape (proposedFan raw) raw (names raw)) :
    let fan := proposedFan raw
    let satellites := ((List.finRange fan.edges.length).map fan.width).sum
    m = (coreLabels raw).length + satellites ∧ raw.length = fan.edges.length + 2 * satellites := by
  have tapes := (inventories_iff raw simple ordered).mp shape
  have vertices := tapes.1.length_eq.symm
  have edges := tapes.2.length_eq.symm
  simp only [List.length_finRange,List.length_map] at vertices
  simp only [normalizedEdges,namedEdges,List.length_map] at edges
  have emitted := emitted_sizes (proposedFan raw)
  exact ⟨vertices.trans emitted.1,edges.trans emitted.2⟩

end NPFormal.DeletionFanScanInventory
