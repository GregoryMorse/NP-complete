import SelectorIncidence

namespace NPFormal.SelectorSource

open SelectorLabels SelectorGraph SelectorIncidence

/-- Pack the source labels in order after the anchor is removed. -/
def pack {k : Nat} (anchor u : Fin (k+1)) (away : u ≠ anchor) : Fin k :=
  ⟨if u.val < anchor.val then u.val else u.val-1, by
    have different : u.val ≠ anchor.val := fun h => away (Fin.ext h)
    have ub := u.isLt
    have ab := anchor.isLt
    split <;> omega⟩

def expand {k : Nat} (anchor : Fin (k+1)) (u : Fin k) : Fin (k+1) :=
  ⟨if u.val < anchor.val then u.val else u.val+1, by
    have ub := u.isLt
    split <;> omega⟩

theorem expand_away {k : Nat} (anchor : Fin (k+1)) (u : Fin k) :
    expand anchor u ≠ anchor := by
  intro same
  have values := congrArg Fin.val same
  change (if u.val < anchor.val then u.val else u.val+1) = anchor.val at values
  split at values <;> omega

theorem expand_pack {k : Nat} (anchor u : Fin (k+1)) (away : u ≠ anchor) :
    expand anchor (pack anchor u away) = u := by
  have different : u.val ≠ anchor.val := fun h => away (Fin.ext h)
  apply Fin.ext
  by_cases early : u.val < anchor.val
  · simp [pack, expand, early]
  · have late : ¬ u.val-1 < anchor.val := by omega
    have back : u.val-1+1 = u.val := by omega
    simp [pack, expand, early, late, back]

theorem pack_expand {k : Nat} (anchor : Fin (k+1)) (u : Fin k) :
    pack anchor (expand anchor u) (expand_away anchor u) = u := by
  apply Fin.ext
  by_cases early : u.val < anchor.val
  · simp [pack, expand, early]
  · have late : ¬ u.val+1 < anchor.val := by omega
    simp [pack, expand, early, late]

def incidentCount {k : Nat} (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) : Nat :=
  (edges.filter (fun e => decide (e.1 = anchor ∨ e.2 = anchor))).length

private def exteriorBlock {k : Nat} (anchor : Fin (k+1)) (edge : Fin (k+1) × Fin (k+1)) :
    List (Fin k × Fin k) :=
  if h : edge.1 ≠ anchor then
    if j : edge.2 ≠ anchor then [(pack anchor edge.1 h,pack anchor edge.2 j),
      (pack anchor edge.2 j,pack anchor edge.1 h)]
    else []
  else []

def exteriorArcs {k : Nat} (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) :
    List (Fin k × Fin k) :=
  edges.flatMap (exteriorBlock anchor)

private theorem packed_coordinate {k : Nat} (anchor y : Fin (k+1)) (x : Fin k)
    (away : y ≠ anchor) : x = pack anchor y away ↔ expand anchor x = y := by
  constructor
  · intro equality
    rw [equality, expand_pack]
  · intro equality
    subst y
    exact (pack_expand anchor x).symm

private theorem exteriorBlock_mem {k : Nat} (anchor : Fin (k+1))
    (edge : Fin (k+1) × Fin (k+1)) (u v : Fin k) :
    (u,v) ∈ exteriorBlock anchor edge ↔
      (expand anchor u, expand anchor v) = edge ∨ (expand anchor v, expand anchor u) = edge := by
  obtain ⟨a,b⟩ := edge
  by_cases tail : a = anchor
  · subst a
    simp [exteriorBlock, expand_away]
  · by_cases head : b = anchor
    · subst b
      simp [exteriorBlock, expand_away]
    · simp [exteriorBlock, tail, head, packed_coordinate, and_comm]

/-- Every exterior arc restores exactly one of the source edge's orientations. -/
theorem exterior_mem {k : Nat} (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1)))
    (u v : Fin k) :
    (u,v) ∈ exteriorArcs anchor edges ↔
      (expand anchor u, expand anchor v) ∈ edges ∨ (expand anchor v, expand anchor u) ∈ edges := by
  unfold exteriorArcs
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨edge, inEdges, inBlock⟩
    rcases (exteriorBlock_mem anchor edge u v).mp inBlock with forward | backward
    · exact Or.inl (forward.symm ▸ inEdges)
    · exact Or.inr (backward.symm ▸ inEdges)
  · intro h
    rcases h with forward | backward
    · exact ⟨_,forward,(exteriorBlock_mem anchor _ u v).mpr (Or.inl rfl)⟩
    · exact ⟨_,backward,(exteriorBlock_mem anchor _ u v).mpr (Or.inr rfl)⟩

theorem exterior_loopless {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (simple : ∀ e ∈ edges, e.1 ≠ e.2)
    (e : Fin k × Fin k) (mem : e ∈ exteriorArcs anchor edges) : e.1 ≠ e.2 := by
  obtain ⟨u,v⟩ := e
  intro same
  change u = v at same
  subst v
  rcases (exterior_mem anchor edges u u).mp mem with edge | edge <;> exact simple _ edge rfl

private theorem exteriorBlock_nodup {k : Nat} (anchor : Fin (k+1))
    (edge : Fin (k+1) × Fin (k+1)) (different : edge.1 ≠ edge.2) :
    (exteriorBlock anchor edge).Nodup := by
  obtain ⟨u,v⟩ := edge
  by_cases tail : u = anchor
  · simp [exteriorBlock,tail]
  · by_cases head : v = anchor
    · simp [exteriorBlock,head]
    · have kept : pack anchor u tail ≠ pack anchor v head := by
        intro same
        apply different
        simpa only [expand_pack] using congrArg (expand anchor) same
      simp [exteriorBlock,tail,head,kept,Ne.symm kept]

theorem exterior_nodup {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (unique : edges.Nodup)
    (ordered : ∀ e ∈ edges, e.1.val < e.2.val) :
    (exteriorArcs anchor edges).Nodup := by
  induction edges with
  | nil => simp [exteriorArcs]
  | cons edge rest ih =>
    obtain ⟨fresh, tailUnique⟩ := List.nodup_cons.mp unique
    have order := ordered edge (List.mem_cons_self ..)
    have ne : edge.1 ≠ edge.2 := fun same => (Nat.ne_of_lt order) (congrArg Fin.val same)
    rw [exteriorArcs, List.flatMap_cons, List.nodup_append]
    refine ⟨exteriorBlock_nodup anchor edge ne, ih tailUnique (fun e mem => ordered e (List.mem_cons_of_mem _ mem)),?_⟩
    intro a atHead b atTail same
    subst b
    obtain ⟨other, inTail, inOther⟩ := List.mem_flatMap.mp atTail
    have orderOther := ordered other (List.mem_cons_of_mem _ inTail)
    obtain ⟨u,v⟩ := a
    have front := (exteriorBlock_mem anchor edge u v).mp atHead
    have back := (exteriorBlock_mem anchor other u v).mp inOther
    apply fresh
    suffices other = edge by exact this ▸ inTail
    rcases front with e | e <;> rcases back with f | f
    · exact f.symm.trans e
    · rw [← e] at order
      rw [← f] at orderOther
      exact (Nat.lt_asymm order orderOther).elim
    · rw [← e] at order
      rw [← f] at orderOther
      exact (Nat.lt_asymm order orderOther).elim
    · exact f.symm.trans e

theorem emitted_exterior_iff {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) (u v : Fin k) :
    adjacent pairs (exteriorArcs anchor edges) (label (.exterior u)) (label (.exterior v)) = true ↔
      (expand anchor u, expand anchor v) ∈ edges ∨ (expand anchor v, expand anchor u) ∈ edges :=
  (exterior_adjacent pairs (exteriorArcs anchor edges) u v).trans (exterior_mem anchor edges u v)

theorem emitted_simple {p k : Nat} (pairs : Fin p → Fin k × Fin k) (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (unique : edges.Nodup)
    (ordered : ∀ e ∈ edges, e.1.val < e.2.val) :
    (emit pairs (exteriorArcs anchor edges)).Nodup ∧
      ∀ v, adjacent pairs (exteriorArcs anchor edges) v v = false := by
  refine ⟨emit_nodup _ _ (exterior_nodup anchor edges unique ordered), emit_loopless _ _ ?_⟩
  exact exterior_loopless anchor edges (fun e mem eq => Nat.ne_of_lt (ordered e mem) (congrArg Fin.val eq))

theorem exterior_size {k : Nat} (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) :
    (exteriorArcs anchor edges).length = 2 * (edges.length - incidentCount anchor edges) := by
  have sum : (exteriorArcs anchor edges).length + 2 * incidentCount anchor edges = 2 * edges.length := by
    induction edges with
    | nil => rfl
    | cons e rest ih =>
      obtain ⟨u,v⟩ := e
      by_cases a : u = anchor <;> by_cases b : v = anchor <;>
        simp [exteriorArcs, exteriorBlock, incidentCount, a, b] at ih ⊢ <;> omega
  omega

theorem emitted_arc_count {p k : Nat} (pairs : Fin p → Fin k × Fin k) (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) :
    (emit pairs (exteriorArcs anchor edges)).length = 2 * (edges.length - incidentCount anchor edges) + 24*p := by
  rw [emit_size, exterior_size, Nat.add_comm]

end NPFormal.SelectorSource
