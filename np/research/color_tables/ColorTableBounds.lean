import ColorTableBridge

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ColorTableBounds
open ColorTableBridge
open FiniteRegions (card)

def intersection (left right : List Nat) : Nat := card left right.contains

private theorem kept_equal (x : Nat) (right : List Nat) (unique : right.Nodup) :
    card right (fun y => x == y) = if x ∈ right then 1 else 0 := by
  by_cases present : x ∈ right
  · rw [ite_eq_left present]
    have member : x ∈ right.filter (fun y => x == y) :=
      List.mem_filter.mpr ⟨present, by simp⟩
    have subset : ∀ a ∈ right.filter (fun y => x == y), a ∈ [x] := by
      intro a ha
      exact List.mem_singleton.mpr (eq_of_beq (List.mem_filter.mp ha).2).symm
    have lower := List.length_pos_of_mem member
    have filtered : (right.filter (fun y => x == y)).Nodup := unique.filter _
    have upper := filtered.length_le_of_subset subset
    change (right.filter (fun y => x == y)).length = 1
    simp only [List.length_cons, List.length_nil] at upper
    omega
  · rw [ite_eq_right present]
    have empty : right.filter (fun y => x == y) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a member
      obtain ⟨inside, bit⟩ := List.mem_filter.mp member
      exact present ((eq_of_beq bit).symm ▸ inside)
    simp [card, empty]

theorem rows_count (left right : List Nat) (unique : right.Nodup) :
    (rows left right).length + intersection left right = left.length * right.length := by
  induction left with
  | nil => simp [rows, intersection, card]
  | cons x tail ih =>
      have complement := FiniteRegions.card_complement right (fun y => x == y)
      rw [kept_equal x right unique] at complement
      have add : intersection (x :: tail) right =
          intersection tail right + (if x ∈ right then 1 else 0) := by
        by_cases present : x ∈ right <;> simp [intersection, card, present]
      have count : (rows (x :: tail) right).length =
          card right (fun y => !(x == y)) + (rows tail right).length := by
        simp [rows, card, bne]
      rw [count, add]
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega

theorem edge_profile (compact : Bool) (p : Lists) :
    let b := output compact p
    let es := kept compact p
    b.n = p.graph.n ∧
      b.tables.length = es.length ∧
      (b.tables.map (fun t => t.scope.length)).sum = 2 * es.length ∧
      (b.tables.map (fun t => t.tuples.length)).sum =
        (es.map (fun e => (p.domains e.1).length * (p.domains e.2).length -
          intersection (p.domains e.1) (p.domains e.2))).sum := by
  change p.graph.n = p.graph.n ∧
    ((kept compact p).map (edgeTable p)).length = (kept compact p).length ∧
    (((kept compact p).map (edgeTable p)).map (fun t => t.scope.length)).sum = 2 * (kept compact p).length ∧ _
  refine ⟨rfl, List.length_map _, ?_, ?_⟩
  · simp [List.map_map, Function.comp_def, edgeTable, List.map_const', List.sum_replicate_nat, Nat.mul_comm]
  · simp only [output, List.map_map]
    congr 1
    apply List.map_congr_left
    intro edge _
    have h := rows_count (p.domains edge.1) (p.domains edge.2) (p.unique edge.2)
    change (rows (p.domains edge.1) (p.domains edge.2)).length = _
    omega

/-- Every table uses the same two endpoint columns. Tables are conjoined.
    No auxiliary values or coordinates are available in this class. -/
def Represents (left right : List Nat) (tables : List (List (List Nat))) : Prop :=
  ∀ x ∈ left, ∀ y ∈ right, (∀ table ∈ tables, [x, y] ∈ table) ↔ x ≠ y

def compactTape (left right : List Nat) : List (List (List Nat)) :=
  if active left right then [rows left right] else []

theorem compact_local (left right : List Nat) : Represents left right (compactTape left right) := by
  intro x hx y hy
  cases on : active left right
  · have ne : x ≠ y := by
      intro same
      have found := (active_iff _ _).mpr ⟨x, hx, same.symm ▸ hy⟩
      simp [on] at found
    simp [compactTape, on, ne]
  · simp [compactTape, on, pair_iff, hx, hy]

theorem local_minimum (left right : List Nat) (hl : left.Nodup) (hr : right.Nodup)
    (tables : List (List (List Nat))) (faithful : Represents left right tables) :
    (compactTape left right).length ≤ tables.length ∧
    ((compactTape left right).map List.length).sum ≤ (tables.map List.length).sum := by
  cases on : active left right
  · simp [compactTape, on]
  · obtain ⟨x, hx, hy⟩ := (active_iff _ _).mp on
    have excluded : ¬ ∀ table ∈ tables, [x, x] ∈ table :=
      fun admitted => (faithful x hx x hy).mp admitted rfl
    cases tables with
    | nil => exact False.elim (excluded (by simp))
    | cons table rest =>
        have included (row : List Nat) (member : row ∈ rows left right) : row ∈ table := by
          obtain ⟨a, ha, b, hb, ne, rfl⟩ := rows_iff.mp member
          exact ((faithful a ha b hb).mpr ne) table (by simp)
        have lower := (rows_nodup hl hr).length_le_of_subset included
        simp [compactTape, on]
        omega

end NPFormal.ColorTableBounds
