import DeletionFanParser
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanScan
open TightCoverBudget DeletionFan DeletionFanParser
open DeletionFanRaw (rawAdjacent)

theorem mem_neighbors {m : Nat} (raw : Edges m) (v u : Fin m) :
    u ∈ neighbors raw v ↔ rawAdjacent raw v u := by
  simp [neighbors]

theorem neighbors_sorted {m : Nat} (raw : Edges m) (v : Fin m) :
    (neighbors raw v).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  exact List.pairwise_lt_finRange _

theorem outside_degree {m : Nat} (raw : Edges m) (v : Fin m)
    (outside : coreVertex raw v = false) : (neighbors raw v).length = 2 := by
  unfold coreVertex at outside
  generalize neighbors raw v = row at outside ⊢
  rcases row with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · contradiction
  · contradiction
  · rfl
  · contradiction

theorem mem_core {m : Nat} (raw : Edges m) (v : Fin m) :
    v ∈ coreLabels raw ↔ coreVertex raw v = true := by
  simp [coreLabels]

theorem core_sorted {m : Nat} (raw : Edges m) :
    (coreLabels raw).Pairwise (· < ·) := by
  apply List.Pairwise.filter
  exact List.pairwise_lt_finRange _

theorem core_order {m : Nat} (raw : Edges m) (i j : Fin (coreLabels raw).length) :
    (coreLabels raw).get i < (coreLabels raw).get j ↔ i < j := by
  have increasing (x y : Fin (coreLabels raw).length) (order : x < y) :
      (coreLabels raw).get x < (coreLabels raw).get y :=
    List.pairwise_iff_getElem.mp (core_sorted raw) x.val y.val x.isLt y.isLt order
  constructor
  · intro order
    by_cases forward : i < j
    · exact forward
    · by_cases eq : i = j
      · subst j
        omega
      · have different : i.val ≠ j.val := fun h => eq (Fin.ext h)
        have backward := increasing j i (by omega)
        omega
  · exact increasing i j

theorem core_injective {m : Nat} (raw : Edges m) : Function.Injective (coreLabels raw).get := by
  intro i j eq
  have unique : (coreLabels raw).Nodup := (List.nodup_finRange m).filter _
  exact Fin.ext (unique.eq_of_getElem_eq i.isLt j.isLt eq)

theorem mem_base {m : Nat} (raw : Edges m) (i j : Fin (coreLabels raw).length) :
    (i,j) ∈ base raw ↔ i < j ∧ rawAdjacent raw ((coreLabels raw).get i) ((coreLabels raw).get j) := by
  simp [base, List.mem_flatMap]

theorem mem_group {m : Nat} (raw : Edges m) (v : Fin m)
    (e : Fin (coreLabels raw).length × Fin (coreLabels raw).length) :
    v ∈ group raw e ↔ coreVertex raw v = false ∧
      neighbors raw v = [(coreLabels raw).get e.1,(coreLabels raw).get e.2] := by
  simp [group]

theorem group_iff_spokes {m : Nat} (raw : Edges m) (v : Fin m)
    (i j : Fin (coreLabels raw).length) (order : i < j) :
    v ∈ group raw (i,j) ↔ coreVertex raw v = false ∧
      rawAdjacent raw v ((coreLabels raw).get i) ∧ rawAdjacent raw v ((coreLabels raw).get j) := by
  let a := (coreLabels raw).get i
  let b := (coreLabels raw).get j
  have ab : a < b := (core_order raw i j).mpr order
  rw [mem_group]
  change (_ ∧ neighbors raw v = [a,b]) ↔ (_ ∧ rawAdjacent raw v a ∧ rawAdjacent raw v b)
  constructor
  · rintro ⟨out, row⟩
    exact ⟨out,(mem_neighbors raw v a).mp (by simp [row]),
      (mem_neighbors raw v b).mp (by simp [row])⟩
  · rintro ⟨out, va, vb⟩
    refine ⟨out,?_⟩
    have len := outside_degree raw v out
    have sorted := neighbors_sorted raw v
    have left := (mem_neighbors raw v a).mpr va
    have right := (mem_neighbors raw v b).mpr vb
    generalize neighbors raw v = row at len sorted left right ⊢
    rcases row with _ | ⟨x, _ | ⟨y, _ | ⟨z, tail⟩⟩⟩
    · simp at len
    · simp at len
    · have xy : x < y := by simpa using sorted
      simp only [List.mem_cons, List.not_mem_nil, or_false] at left right
      rcases left with h | h <;> rcases right with k | k
      · rw [h,k] at ab
        omega
      · simp [h,k]
      · rw [h,k] at ab
        omega
      · rw [h,k] at ab
        omega
    · simp at len

/-- The first graph scan assigns every unused vertex to a base edge joining
    its two core neighbors. This is the production spoke test with the two
    otherwise irrelevant orders of adjacency-set iteration removed. -/
def Assigned {m : Nat} (raw : Edges m) : Prop :=
  ∀ v, coreVertex raw v = false → ∃ e ∈ base raw, v ∈ group raw e

theorem assigned_iff {m : Nat} (raw : Edges m) :
    Assigned raw ↔ ∀ v, coreVertex raw v = false →
      ∃ a b, coreVertex raw a = true ∧ coreVertex raw b = true ∧ a < b ∧
        rawAdjacent raw v a ∧ rawAdjacent raw v b ∧ rawAdjacent raw a b := by
  constructor
  · intro assigned v outside
    obtain ⟨⟨i,j⟩, inBase, member⟩ := assigned v outside
    obtain ⟨order, baseEdge⟩ := (mem_base raw i j).mp inBase
    obtain ⟨_, first, second⟩ := (group_iff_spokes raw v i j order).mp member
    exact ⟨_,_,(mem_core raw _).mp (List.get_mem _ _),
      (mem_core raw _).mp (List.get_mem _ _),(core_order raw i j).mpr order,first,second,baseEdge⟩
  · intro scan v outside
    obtain ⟨a,b,ha,hb,ab,va,vb,edge⟩ := scan v outside
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_core raw a).mpr ha)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((mem_core raw b).mpr hb)
    have order := (core_order raw i j).mp (by simpa only [hi,hj] using ab)
    refine ⟨(i,j),(mem_base raw i j).mpr ⟨order,?_⟩,
      (group_iff_spokes raw v i j order).mpr ⟨outside,?_,?_⟩⟩
    · simpa only [hi,hj] using edge
    · simpa only [hi] using va
    · simpa only [hj] using vb

end NPFormal.DeletionFanScan
