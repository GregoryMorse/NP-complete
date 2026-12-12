import PairLocalTriangle

namespace NPFormal.PairLocalSizes

open SupportedArcs PairLocalDecision PairLocalTriangle

theorem arcs_as_pairs {n : Nat} (a : Adj n) :
    HamiltonianBounds.arcs a =
      (FiniteGraphCounts.allPairs n).values.filter (FiniteGraphCounts.arcPredicate a) := by
  simp only [HamiltonianBounds.arcs, FiniteGraphCounts.allPairs, Enumeration.product, finEnumeration,
    List.filter_flatMap, List.filter_map, Function.comp_def, FiniteGraphCounts.arcPredicate]

theorem arc_mem {n : Nat} (a : Adj n) (u v : Fin n) :
    (u,v) ∈ HamiltonianBounds.arcs a ↔ u ≠ v ∧ a u v = true := by
  rw [arcs_as_pairs, List.mem_filter]
  exact ⟨fun h => ⟨bne_iff_ne.mp (Bool.and_eq_true_iff.mp h.2).1,
      (Bool.and_eq_true_iff.mp h.2).2⟩,
    fun h => ⟨(FiniteGraphCounts.allPairs n).complete _,
      Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr h.1, h.2⟩⟩⟩

theorem masked_arc_list {n : Nat} (mask a : Adj n) :
    HamiltonianBounds.arcs (masked mask a) =
      (HamiltonianBounds.arcs a).filter (fun arc => mask arc.1 arc.2) := by
  simp only [arcs_as_pairs, List.filter_filter]
  congr 1
  funext e
  change (((e.1 != e.2) && (a e.1 e.2 && mask e.1 e.2))) =
    (mask e.1 e.2 && ((e.1 != e.2) && a e.1 e.2))
  simp only [Bool.and_comm, Bool.and_left_comm]

def cut {n : Nat} (u v w : Fin n) (a : Adj n) : Nat :=
  (a v u).toNat + (a w v).toNat + (a u w).toNat

theorem cut_length {n : Nat} (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (a : Adj n) :
    ((HamiltonianBounds.arcs a).filter (fun arc => !permission u v w arc.1 arc.2)).length =
      cut u v w a := by
  let old := HamiltonianBounds.arcs a
  let gone := old.filter (fun arc => !permission u v w arc.1 arc.2)
  let listed : List (Fin n × Fin n) := [(v,u),(w,v),(u,w)]
  let active := listed.filter (fun arc => a arc.1 arc.2)
  have oldUnique : old.Nodup := by
    change (HamiltonianBounds.arcs a).Nodup
    rw [arcs_as_pairs]
    exact (FiniteGraphCounts.allPairs n).nodup.filter _
  have listedUnique : listed.Nodup := by
    simp [listed, uv, uw, vw, Ne.symm uv, Ne.symm uw]
  have belongs (x y : Fin n) : (x,y) ∈ listed ↔ Direction u v w y x := by
    simp [listed, Direction, and_comm]
  have membership (e : Fin n × Fin n) : e ∈ gone ↔ e ∈ active := by
    obtain ⟨x,y⟩ := e
    change (x,y) ∈ old.filter _ ↔ (x,y) ∈ listed.filter _
    rw [List.mem_filter, List.mem_filter]
    change ((x,y) ∈ HamiltonianBounds.arcs a ∧ (!permission u v w x y) = true) ↔
      ((x,y) ∈ listed ∧ a x y = true)
    have invert : (!permission u v w x y) = true ↔ permission u v w x y = false := by
      cases permission u v w x y <;> decide
    rw [arc_mem, belongs, invert, permission_false]
    constructor
    · exact fun ⟨⟨_, existsEdge⟩, side⟩ => ⟨side, existsEdge⟩
    · rintro ⟨side, existsEdge⟩
      have different : x ≠ y := by
        rcases side with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact uv.symm
        · exact vw.symm
        · exact uw
      exact ⟨⟨different, existsEdge⟩, side⟩
  have goneUnique : gone.Nodup := oldUnique.filter _
  have activeUnique : active.Nodup := listedUnique.filter _
  have lower := goneUnique.length_le_of_subset (fun e h => (membership e).mp h)
  have upper := activeUnique.length_le_of_subset (fun e h => (membership e).mpr h)
  have sizes : gone.length = active.length := Nat.le_antisymm lower upper
  change gone.length = _
  rw [sizes]
  change (([(v,u),(w,v),(u,w)] : List (Fin n × Fin n)).filter (fun arc => a arc.1 arc.2)).length =
    cut u v w a
  simp only [List.filter_cons, List.filter_nil, cut]
  cases a v u <;> cases a w v <;> cases a u w <;> simp

theorem triangle_size {n : Nat} (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w)
    (a : Adj n) (symmetric : ∀ x y, a x y = a y x) :
    (HamiltonianBounds.arcs (masked (permission u v w) a)).length =
      (FiniteGraphCounts.edges a).length * 2 - cut u v w a := by
  rw [masked_arc_list]
  let keep := fun arc : Fin n × Fin n => permission u v w arc.1 arc.2
  have total := List.length_eq_countP_add_countP keep (l := HamiltonianBounds.arcs a)
  simp only [List.countP_eq_length_filter] at total
  have invert : (fun arc : Fin n × Fin n => decide (¬keep arc = true)) =
      (fun arc => !permission u v w arc.1 arc.2) := by
    funext arc
    unfold keep
    cases permission u v w arc.1 arc.2 <;> rfl
  rw [invert, cut_length u v w uv uw vw, FiniteGraphCounts.doubled a symmetric] at total
  exact Nat.eq_sub_of_add_eq total.symm

theorem decision_size_covered {n : Nat} (large : 3 ≤ n) (mask : Adj n)
    (correct : PairLocalDecision.Correct large mask) :
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      ∀ a : Adj n, (∀ x, a x x = false) →
        (HamiltonianBounds.arcs (masked (permission u v w) a)).length ≤
          (HamiltonianBounds.arcs (masked mask a)).length := by
  obtain ⟨u,v,w,uv,uw,vw,inside⟩ := decision_triangle_dominates large mask correct
  exact ⟨u,v,w,uv,uw,vw,fun a simple => retained_arc_count (inside a simple)⟩

theorem exact_size_covered {n : Nat} (large : 3 ≤ n) (mask : Adj n)
    (correct : PairLocalExact.Correct large mask) :
    ∃ u v w : Fin n, u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
      PairLocalExact.Correct large (permission u v w) ∧
      ∀ a : Adj n, (∀ x, a x x = false) →
        (HamiltonianBounds.arcs (masked (permission u v w) a)).length ≤
          (HamiltonianBounds.arcs (masked mask a)).length := by
  have small := (exact_orders large).mp ⟨mask, correct⟩
  obtain ⟨u,v,w,uv,uw,vw,bounds⟩ := decision_size_covered large mask
    (PairLocalExact.decision_of_exact large mask correct)
  exact ⟨u,v,w,uv,uw,vw,(PairLocalExact.correct_iff_unique large _).mpr
    (unique_small large small u v w uv uw vw), bounds⟩

end NPFormal.PairLocalSizes
