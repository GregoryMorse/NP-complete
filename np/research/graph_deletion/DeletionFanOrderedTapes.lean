import DeletionFanScanOrder
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanOrderedTapes
open TightCoverBudget (Edges)
open DeletionFan (Satellite bundle edge satellites emittedVertices emittedEdges)
open DeletionFanParser (base coreLabels group names proposedFan)
open DeletionFanScanOrder (Lex coreEnds observedBase observedGroup observed_base_eq observed_group_eq)

private theorem all_slots {A : Type} (xs : List A) : (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

private theorem flatMap_slots {A B : Type} (xs : List A) (visit : A → List B) :
    (List.finRange xs.length).flatMap (fun i => visit (xs.get i)) = xs.flatMap visit := by
  calc
    _ = ((List.finRange xs.length).map xs.get).flatMap visit :=
      (List.flatMap_map xs.get visit (List.finRange xs.length)).symm
    _ = _ := by rw [all_slots]

private theorem flatMap_congr {A B : Type} {xs : List A} {visit other : A → List B}
    (same : ∀ a ∈ xs, visit a = other a) : xs.flatMap visit = xs.flatMap other := by
  induction xs with
  | nil => rfl
  | cons a tail ih =>
    simp only [List.flatMap_cons,same a List.mem_cons_self]
    exact congrArg (other a ++ ·) (ih (fun b h => same b (List.mem_cons_of_mem _ h)))

private theorem map_slots {A B C : Type} (xs : List A) (make : Fin xs.length → B)
    (label : B → C) (tag : A → C) (law : ∀ i, label (make i) = tag (xs.get i)) :
    ((List.finRange xs.length).map make).map label = xs.map tag := by
  calc
    _ = (List.finRange xs.length).map (tag ∘ xs.get) := by
      rw [List.map_map]
      exact congrArg (fun f => (List.finRange xs.length).map f) (funext law)
    _ = ((List.finRange xs.length).map xs.get).map tag := by rw [List.map_map]
    _ = _ := congrArg (List.map tag) (all_slots xs)

/-- Each record carries the raw base edge and the satellite attached to it.
    The nested scan visits the base edge first and then ascending labels. -/
def observedSatellites {m : Nat} (raw : Edges m) : List ((Fin m × Fin m) × Fin m) :=
  (observedBase raw).flatMap fun e => (observedGroup raw e).map (fun v => (e,v))

def namedSatellites {m : Nat} (raw : Edges m) : List ((Fin m × Fin m) × Fin m) :=
  (satellites (proposedFan raw)).map (fun s =>
    (coreEnds raw (edge (proposedFan raw) s.1),names raw (.inr s)))

theorem observed_satellites_eq {m : Nat} (raw : Edges m)
    (ordered : ∀ e ∈ raw, e.1 < e.2) (sorted : raw.Pairwise Lex) :
    observedSatellites raw = namedSatellites raw := by
  have visit (i : Fin (base raw).length) :
      (bundle (proposedFan raw) i).map (fun s =>
        (coreEnds raw (edge (proposedFan raw) s.1),names raw (.inr s))) =
      (group raw ((base raw).get i)).map (fun v => (coreEnds raw ((base raw).get i),v)) := by
    let xs := group raw ((base raw).get i)
    let tag := fun v : Fin m => (coreEnds raw ((base raw).get i),v)
    exact map_slots xs (fun j => (⟨i,j⟩ : Satellite (proposedFan raw)))
      (fun s => (coreEnds raw (edge (proposedFan raw) s.1),names raw (.inr s))) tag (fun _ => rfl)
  let emit := fun e => (group raw e).map (fun v => (coreEnds raw e,v))
  calc
    observedSatellites raw = (base raw).flatMap emit := by
      rw [observedSatellites,observed_base_eq raw ordered sorted,List.flatMap_map]
      apply flatMap_congr
      intro e member
      change (observedGroup raw (coreEnds raw e)).map (fun v => (coreEnds raw e,v)) = emit e
      rw [observed_group_eq raw e member]
    _ = (List.finRange (base raw).length).flatMap (fun i => emit ((base raw).get i)) :=
      (flatMap_slots (base raw) emit).symm
    _ = namedSatellites raw := by
      rw [namedSatellites,satellites,List.map_flatMap]
      apply flatMap_congr
      intro i _
      exact (visit i).symm

def observedVertexTape {m : Nat} (raw : Edges m) : List (Fin m) :=
  coreLabels raw ++ (observedSatellites raw).map Prod.snd

def observedEdgeTape {m : Nat} (raw : Edges m) : Edges m :=
  observedBase raw ++ (observedSatellites raw).flatMap (fun ((a,b),v) => [(a,v),(b,v)])

theorem observed_vertex_tape_eq {m : Nat} (raw : Edges m)
    (ordered : ∀ e ∈ raw, e.1 < e.2) (sorted : raw.Pairwise Lex) :
    observedVertexTape raw = (emittedVertices (proposedFan raw)).map (names raw) := by
  rw [observedVertexTape,observed_satellites_eq raw ordered sorted]
  simp only [namedSatellites,emittedVertices,List.map_append,List.map_map,Function.comp_def]
  change coreLabels raw ++ (satellites (proposedFan raw)).map (fun s => names raw (.inr s)) =
    ((List.finRange (coreLabels raw).length).map (coreLabels raw).get) ++
      (satellites (proposedFan raw)).map (fun s => names raw (.inr s))
  rw [all_slots]

theorem observed_edge_tape_eq {m : Nat} (raw : Edges m)
    (ordered : ∀ e ∈ raw, e.1 < e.2) (sorted : raw.Pairwise Lex) :
    observedEdgeTape raw = DeletionFanRaw.namedEdges (proposedFan raw) (names raw) := by
  rw [observedEdgeTape,observed_base_eq raw ordered sorted,observed_satellites_eq raw ordered sorted]
  simp only [namedSatellites,List.flatMap_map,DeletionFanRaw.namedEdges,emittedEdges,List.map_append,
    List.map_map,List.map_flatMap,Function.comp_def] <;> rfl

end NPFormal.DeletionFanOrderedTapes
