import SelectorLabels

namespace NPFormal.SelectorGraph

open SelectorLabels

abbrev Arc (p k : Nat) := Vertex p k × Vertex p k

/-- All 24 arcs owned by one pair. This includes the negative unary detours,
    the row's connector arcs, and its exterior attachments. -/
def pairArcs {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p) : List (Arc p k) :=
  let r := Vertex.row (k := k) i
  let entry := Vertex.port i false
  let exit := Vertex.port i true
  let before := Vertex.connector i.castSucc
  let after := Vertex.connector i.succ
  let root := Vertex.connector (0 : Fin (p+1))
  let terminal := Vertex.connector (Fin.last p)
  [(r 0,r 1), (r 1,r 0), (r 1,r 2),
   (r 2,r 3), (r 3,r 2), (r 3,r 4), (r 4,r 3), (r 4,r 5),
   (r 5,r 6), (r 6,r 5), (r 6,r 7), (r 7,r 6),
   (r 2,entry), (entry,r 1), (r 5,exit), (exit,r 4),
   (before,r 0), (before,r 7), (r 0,after), (r 7,after),
   (terminal,entry), (entry,.exterior (pairs i).1), (.exterior (pairs i).2,exit), (exit,root)]

def exteriorArc {p k : Nat} (e : Fin k × Fin k) : Arc p k :=
  (.exterior e.1,.exterior e.2)

def typedArcs {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) : List (Arc p k) :=
  (List.finRange p).flatMap (pairArcs pairs) ++ outside.map exteriorArc

def labelArc {p k : Nat} (e : Arc p k) : Fin (11*p+1+k) × Fin (11*p+1+k) :=
  (label e.1,label e.2)

def emit {p k : Nat} (pairs : Fin p → Fin k × Fin k) (outside : List (Fin k × Fin k)) :
    List (Fin (11*p+1+k) × Fin (11*p+1+k)) :=
  (typedArcs pairs outside).map labelArc

def adjacent {p k : Nat} (pairs : Fin p → Fin k × Fin k) (outside : List (Fin k × Fin k))
    (u v : Fin (11*p+1+k)) : Bool :=
  decide ((u,v) ∈ emit pairs outside)

theorem labelArc_injective {p k : Nat} : Function.Injective (@labelArc p k) := by
  intro e f same
  exact Prod.ext (label_injective (congrArg Prod.fst same)) (label_injective (congrArg Prod.snd same))

private theorem exteriorArc_injective {p k : Nat} : Function.Injective (@exteriorArc p k) := by
  intro e f same
  exact Prod.ext (Vertex.exterior.inj (congrArg Prod.fst same))
    (Vertex.exterior.inj (congrArg Prod.snd same))

theorem adjacent_roles {p k : Nat} (pairs : Fin p → Fin k × Fin k) (outside : List (Fin k × Fin k))
    (u v : Vertex p k) : adjacent pairs outside (label u) (label v) = true ↔
      (u,v) ∈ typedArcs pairs outside := by
  simp only [adjacent, decide_eq_true_eq, emit, List.mem_map]
  exact ⟨fun ⟨e, inArcs, eq⟩ => labelArc_injective (show labelArc e = labelArc (u,v) from eq) ▸ inArcs,
    fun mem => ⟨(u,v),mem,rfl⟩⟩

def vertexOwner {p k : Nat} : Vertex p k → Option (Fin p)
  | .row i _ | .port i _ => some i
  | _ => none

def arcOwner {p k : Nat} (e : Arc p k) : Option (Fin p) :=
  match vertexOwner e.1 with
  | some i => some i
  | none => vertexOwner e.2

theorem pairArcs_owner {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p)
    (e : Arc p k) (mem : e ∈ pairArcs pairs i) : arcOwner e = some i := by
  simp only [pairArcs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> rfl

theorem pairArcs_nodup {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p) :
    (pairArcs pairs i).Nodup := by
  simp [pairArcs, List.nodup_cons]

theorem pairArcs_loopless {p k : Nat} (pairs : Fin p → Fin k × Fin k) (i : Fin p)
    (e : Arc p k) (mem : e ∈ pairArcs pairs i) : e.1 ≠ e.2 := by
  simp only [pairArcs, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> simp

private theorem pairBlocks_nodup {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (rows : List (Fin p)) (unique : rows.Nodup) : (rows.flatMap (pairArcs pairs)).Nodup := by
  induction rows with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
    change (i :: rest).flatMap (pairArcs pairs) |>.Pairwise (· ≠ ·)
    rw [List.flatMap_cons, List.pairwise_append]
    refine ⟨pairArcs_nodup pairs i,ih tailUnique,?_⟩
    intro e mem f mem' eq
    subst f
    obtain ⟨j, inRest, inBlock⟩ := List.mem_flatMap.mp mem'
    have owners := (pairArcs_owner pairs i e mem).symm.trans (pairArcs_owner pairs j e inBlock)
    exact fresh ((Option.some.inj owners).symm ▸ inRest)

theorem emit_nodup {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (unique : outside.Nodup) :
    (emit pairs outside).Nodup := by
  change ((typedArcs pairs outside).map labelArc).Pairwise (· ≠ ·)
  rw [List.pairwise_map]
  have source : (typedArcs pairs outside).Nodup := by
    change ((List.finRange p).flatMap (pairArcs pairs) ++ outside.map exteriorArc).Pairwise (· ≠ ·)
    rw [List.pairwise_append]
    refine ⟨pairBlocks_nodup pairs _ (List.nodup_finRange _), ?_, ?_⟩
    · rw [List.pairwise_map]
      exact unique.imp (fun ne eq => ne (exteriorArc_injective eq))
    · intro e mem f mem' same
      subst f
      obtain ⟨j, _, inBlock⟩ := List.mem_flatMap.mp mem
      obtain ⟨x, _, eq⟩ := List.mem_map.mp mem'
      have owned := pairArcs_owner pairs j e inBlock
      rw [← eq] at owned
      cases owned
  exact source.imp (fun ne eq => ne (labelArc_injective eq))

theorem emit_loopless {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (loopless : ∀ e ∈ outside, e.1 ≠ e.2) (u : Fin (11*p+1+k)) :
    adjacent pairs outside u u = false := by
  let v := vertexAt u
  have labeled : label v = u := label_vertexAt u
  rw [← labeled]
  apply Bool.eq_false_iff.mpr
  intro active
  have used := (adjacent_roles pairs outside v v).mp active
  change (v,v) ∈ (List.finRange p).flatMap (pairArcs pairs) ++ outside.map exteriorArc at used
  rcases List.mem_append.mp used with inside | outer
  · obtain ⟨i, _, inBlock⟩ := List.mem_flatMap.mp inside
    exact pairArcs_loopless pairs i (v,v) inBlock rfl
  · obtain ⟨e, inOuter, eq⟩ := List.mem_map.mp outer
    have same := (congrArg Prod.fst eq).trans (congrArg Prod.snd eq).symm
    exact loopless e inOuter (Vertex.exterior.inj same)

private theorem pairBlocks_length {p k : Nat} (pairs : Fin p → Fin k × Fin k) (rows : List (Fin p)) :
    (rows.flatMap (pairArcs pairs)).length = 24 * rows.length := by
  induction rows with
  | nil => rfl
  | cons i rest ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons]
    have block : (pairArcs pairs i).length = 24 := rfl
    omega

theorem emit_size {p k : Nat} (pairs : Fin p → Fin k × Fin k) (outside : List (Fin k × Fin k)) :
    (emit pairs outside).length = 24*p + outside.length := by
  simp only [emit, List.length_map, typedArcs, List.length_append, pairBlocks_length, List.length_finRange]

end NPFormal.SelectorGraph
