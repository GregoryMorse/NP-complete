import DeletionGuardedPortMinimum
import NPFormal.CountedProjection
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortEmission
open DeletionFan (Fan edge edge_member)
open DeletionPorts (Direction directions origin destination)
open DeletionAsymmetricPorts (Layout Vertex Arc Path start finish)

private theorem nodup_map {A B : Type} (f : A → B) (injective : Function.Injective f)
    {xs : List A} (distinct : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    obtain ⟨outside, noRepeat⟩ := List.nodup_cons.mp distinct
    apply List.nodup_cons.mpr
    refine ⟨?_, ih noRepeat⟩
    intro found
    obtain ⟨y, member, same⟩ := List.mem_map.mp found
    exact outside (injective same ▸ member)

private theorem nodup_blocks {A B : Type} (emit : A → List B) {xs : List A}
    (distinct : xs.Nodup) (within : ∀ i, (emit i).Nodup)
    (between : ∀ i j x, x ∈ emit i → x ∈ emit j → i = j) : (xs.flatMap emit).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons i rest ih =>
    obtain ⟨outside, noRepeat⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨within i, ih noRepeat, ?_⟩
    intro x there y elsewhere equal
    subst y
    obtain ⟨j, member, found⟩ := List.mem_flatMap.mp elsewhere
    exact outside (between i j x there found ▸ member)

theorem directions_nodup {n : Nat} (p : Fan n) : (directions p).Nodup := by
  unfold directions
  apply nodup_blocks _ (List.nodup_finRange _) (fun _ => by simp)
  intro i j d left right
  have first {k : Fin p.edges.length} (h : d ∈ [(k,false),(k,true)]) : d.1 = k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  exact (first left).symm.trans (first right)

theorem vertices_nodup {n : Nat} {p : Fan n} (l : Layout p) : (DeletionPortRaw.vertices l).Nodup := by
  let owner : Vertex l → Fin n ⊕ Direction p
    | .entry i | .exit i => .inl i
    | .detour d => .inr d.1
  have coreOwner (i : Fin n) (v : Vertex l) (h : v ∈ [.entry i, .exit i]) : owner v = .inl i := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have detourOwner (d : Direction p) (v : Vertex l)
      (h : v ∈ (List.finRange (l.detours d)).map (fun j => Vertex.detour ⟨d,j⟩)) : owner v = .inr d := by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
    rfl
  unfold DeletionPortRaw.vertices
  apply List.nodup_append.mpr
  refine ⟨nodup_blocks _ (List.nodup_finRange _) (fun _ => by simp) ?_,
    nodup_blocks _ (directions_nodup p) ?_ ?_, ?_⟩
  · intro i j v first second
    exact Sum.inl.inj ((coreOwner i v first).symm.trans (coreOwner j v second))
  · intro d
    apply nodup_map _ _ (List.nodup_finRange _)
    intro i j eq
    simpa using eq
  · intro d e v first second
    exact Sum.inr.inj ((detourOwner d v first).symm.trans (detourOwner e v second))
  · intro v core w detour eq
    subst w
    obtain ⟨i, _, plain⟩ := List.mem_flatMap.mp core
    obtain ⟨d, _, privatePath⟩ := List.mem_flatMap.mp detour
    have impossible := (coreOwner i v plain).symm.trans (detourOwner d v privatePath)
    cases impossible

private theorem block_arcs_nodup {n : Nat} {p : Fan n} (l : Layout p) (d : Direction p) :
    (DeletionAsymmetricPorts.directArcs l d ++ DeletionAsymmetricPorts.pathArcs l d).Nodup := by
  have pathBlock {j : Fin (l.detours d)} {a : Arc l} (member : a ∈ [.first ⟨d,j⟩, .last ⟨d,j⟩]) :
      a = .first ⟨d,j⟩ ∨ a = .last ⟨d,j⟩ := by simpa using member
  have paths : (DeletionAsymmetricPorts.pathArcs l d).Nodup := by
    unfold DeletionAsymmetricPorts.pathArcs
    apply nodup_blocks _ (List.nodup_finRange _) (fun _ => by simp)
    intro i j a first second
    rcases pathBlock first with eq | eq <;> subst a <;>
      rcases pathBlock second with eq | eq <;> simp at eq <;> exact eq
  by_cases present : l.direct d = true
  · have direct : DeletionAsymmetricPorts.directArcs l d = [.direct d present] := by
      simp [DeletionAsymmetricPorts.directArcs, present]
    rw [direct, List.singleton_append, List.nodup_cons]
    refine ⟨?_, paths⟩
    intro member
    obtain ⟨j, _, h⟩ := List.mem_flatMap.mp member
    rcases pathBlock h with eq | eq <;> cases eq
  · simpa [DeletionAsymmetricPorts.directArcs, present] using paths

theorem arcs_nodup {n : Nat} {p : Fan n} (l : Layout p) : (DeletionPortRaw.arcs l).Nodup := by
  let owner : Arc l → Option (Direction p)
    | .internal _ => none
    | .direct d _ => some d
    | .first d | .last d => some d.1
  have owned (d : Direction p) (a : Arc l)
      (member : a ∈ DeletionAsymmetricPorts.directArcs l d ++ DeletionAsymmetricPorts.pathArcs l d) :
      owner a = some d := by
    rcases List.mem_append.mp member with direct | detour
    · by_cases present : l.direct d = true
      · have eq : a = .direct d present := by simpa [DeletionAsymmetricPorts.directArcs, present] using direct
        simp [eq, owner]
      · simp [DeletionAsymmetricPorts.directArcs, present] at direct
    · obtain ⟨j, _, h⟩ := List.mem_flatMap.mp detour
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> rfl
  unfold DeletionPortRaw.arcs DeletionAsymmetricPorts.auxArcs
  apply List.nodup_append.mpr
  refine ⟨nodup_map _ (by intro i j h; exact Arc.internal.inj h) (List.nodup_finRange _),
    nodup_blocks _ (directions_nodup p) (block_arcs_nodup l) ?_, ?_⟩
  · intro d e a first second
    exact Option.some.inj ((owned d a first).symm.trans (owned e a second))
  · intro a internal b auxiliary eq
    subst b
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp internal
    obtain ⟨d, _, h⟩ := List.mem_flatMap.mp auxiliary
    have impossible : none = some d := owned d (.internal i) h
    cases impossible

def vertexRank {n : Nat} {p : Fan n} (l : Layout p) :
    WitnessEquiv (Vertex l) (Fin (DeletionPortRaw.vertices l).length) :=
  Enumeration.index ⟨DeletionPortRaw.vertices l, vertices_nodup l, DeletionPortRaw.vertex_member l⟩

def arcRank {n : Nat} {p : Fan n} (l : Layout p) :
    WitnessEquiv (Arc l) (Fin (DeletionPortRaw.arcs l).length) :=
  Enumeration.index ⟨DeletionPortRaw.arcs l, arcs_nodup l, DeletionPortRaw.arc_member l⟩

def endpoints {n : Nat} {p : Fan n} (l : Layout p) :
    Arc l → Fin (DeletionPortRaw.vertices l).length × Fin (DeletionPortRaw.vertices l).length :=
  let index := (vertexRank l).encode
  fun a => (index (start a), index (finish a))

def raw {n : Nat} {p : Fan n} (l : Layout p) : TightCoverBudget.Edges (DeletionPortRaw.vertices l).length :=
  (DeletionPortRaw.arcs l).map (endpoints l)

def arcID {n : Nat} {p : Fan n} (l : Layout p) : Arc l → Fin (raw l).length :=
  let index := (arcRank l).encode
  fun a => Fin.cast (List.length_map (endpoints l)).symm (index a)

private theorem certified {A : Type} {m : Nat} (e : WitnessEquiv A (Fin m)) {xs : List A}
    (distinct : xs.Nodup) (complete : ∀ a, a ∈ xs) : DeletionFiniteLabels.Certified xs e.encode :=
  ⟨nodup_map e.encode (by intro a b same; exact e.encode_injective same) distinct,
   fun i => List.mem_map.mpr ⟨e.decode i, complete _, e.encode_decode i⟩⟩

theorem shape {n : Nat} {p : Fan n} (l : Layout p) :
    DeletionPortRaw.Shape l (raw l) (vertexRank l).encode (arcID l) := by
  refine ⟨certified (vertexRank l) (vertices_nodup l) (DeletionPortRaw.vertex_member l), ?_, ?_⟩
  · let ranked : WitnessEquiv (Arc l) (Fin (raw l).length) := {
      encode := arcID l
      decode := fun i => (arcRank l).decode (Fin.cast (List.length_map (endpoints l)) i)
      decode_encode := fun a => (arcRank l).decode_encode a
      encode_decode := fun i => by
        apply Fin.ext
        have agreement := (arcRank l).encode_decode (Fin.cast (List.length_map (endpoints l)) i)
        exact congrArg (fun j : Fin (DeletionPortRaw.arcs l).length => j.val) agreement }
    exact certified ranked (arcs_nodup l) (DeletionPortRaw.arc_member l)
  · intro a
    change ((DeletionPortRaw.arcs l).map (endpoints l))[((arcRank l).encode a).val] = endpoints l a
    rw [List.getElem_map]
    exact congrArg (endpoints l) ((arcRank l).decode_encode a)

private theorem direction_injective {n : Nat} {p : Fan n} (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) :
    Function.Injective (fun d : Direction p => (origin p d, destination p d)) := by
  intro ⟨i, side⟩ ⟨j, other⟩ eq
  have left := congrArg Prod.fst eq
  have right := congrArg Prod.snd eq
  have index (same : edge p i = edge p j) : i = j :=
    Fin.ext (unique.eq_of_getElem_eq i.isLt j.isLt same)
  have smaller (t : Fin p.edges.length) := ordered (edge p t) (edge_member p t)
  cases side <;> cases other <;> simp [origin, destination] at left right
  · exact Prod.ext (index (Prod.ext left right)) rfl
  · have reversed : (edge p j).2 < (edge p j).1 := by simpa only [left, right] using smaller i
    have forward := smaller j
    omega
  · have reversed : (edge p j).2 < (edge p j).1 := by simpa only [left, right] using smaller i
    have forward := smaller j
    omega
  · exact Prod.ext (index (Prod.ext right left)) rfl

private theorem endpoints_injective {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) : Function.Injective (endpoints l) := by
  intro a b same
  have left : start a = start b := (vertexRank l).encode_injective (congrArg Prod.fst same)
  have right : finish a = finish b := (vertexRank l).encode_injective (congrArg Prod.snd same)
  cases a <;> cases b <;> simp [start, finish] at left right ⊢
  all_goals first | assumption | exact direction_injective unique ordered (Prod.ext left right)

theorem raw_simple {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) : (raw l).Nodup :=
  nodup_map (endpoints l) (endpoints_injective l unique ordered) (arcs_nodup l)

theorem raw_loopless {n : Nat} {p : Fan n} (l : Layout p) (i : Fin (DeletionPortRaw.vertices l).length) :
    (i,i) ∉ raw l := by
  intro present
  obtain ⟨a, _, ends⟩ := List.mem_map.mp present
  have left := congrArg Prod.fst ends
  have right := congrArg Prod.snd ends
  have loop : start a = finish a := (vertexRank l).encode_injective (left.trans right.symm)
  cases a <;> simp [start, finish] at loop

/-- Compute each guarded width once and share it across both directions and all label lookups. -/
def cachedCheapest {n : Nat} (p : Fan n) (budget : Nat) : Layout p :=
  let widths := Array.ofFn (fun i : Fin p.edges.length => DeletionCoverWidthMinimum.leastWidth p budget i - 1)
  { direct := fun _ => true
    detours := fun d => widths[d.1.val]'(by simp [widths]) }

theorem cached_cheapest {n : Nat} (p : Fan n) (budget : Nat) :
    cachedCheapest p budget = DeletionGuardedPortMinimum.cheapest p budget := by
  simp [cachedCheapest, DeletionGuardedPortMinimum.cheapest, Array.getElem_ofFn]

def minimizer {n : Nat} (p : Fan n) (budget : Nat) := raw (cachedCheapest p budget)

theorem minimizer_sizes {n : Nat} (p : Fan n) (budget : Nat) :
    ((DeletionPortRaw.vertices (cachedCheapest p budget)).length,
        (minimizer p budget).length) = DeletionGuardedPortMinimum.sizes (DeletionGuardedPortMinimum.cheapest p budget) :=
  (DeletionGuardedPortMinimum.labeled_sizes (shape (cachedCheapest p budget))).trans
    (congrArg DeletionGuardedPortMinimum.sizes (cached_cheapest p budget))

theorem minimizer_attained {n : Nat} {p : Fan n} (l : Layout p) (budget : Nat) (nonempty : p.edges ≠ [])
    (accepted : DeletionBitmapCoverGuard.check (DeletionAsymmetricPorts.costs l) budget = true) :
    (DeletionPortRaw.vertices (cachedCheapest p budget)).length ≤
        (DeletionPortRaw.vertices l).length ∧ (minimizer p budget).length ≤ (raw l).length := by
  have bound := DeletionGuardedPortMinimum.sizes_minimum l budget nonempty accepted
  rw [← minimizer_sizes p budget, ← DeletionGuardedPortMinimum.labeled_sizes (shape l)] at bound
  exact bound

def tight_witnesses {n : Nat} (p : Fan n) (nonempty : p.edges ≠ []) :
    WitnessEquiv (DeletionPortRaw.RawWords (minimizer p (DeletionCoverWidthMinimum.lower p.edges))
      (DeletionCoverWidthMinimum.lower p.edges))
      {w // TightCoverBudget.covers p.edges w ∧
        TightCoverBudget.selectedCount w = DeletionCoverWidthMinimum.lower p.edges} := by
  let floor := DeletionCoverWidthMinimum.lower p.edges
  have accepted : DeletionBitmapCoverGuard.check
      (DeletionAsymmetricPorts.costs (cachedCheapest p floor)) floor = true := by
    rw [cached_cheapest]
    exact DeletionGuardedPortMinimum.cheapest_passes p floor nonempty
  exact DeletionGuardedPortMinimum.tight_witnesses (shape (cachedCheapest p floor)) nonempty accepted

end NPFormal.DeletionPortEmission
