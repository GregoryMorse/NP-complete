import AnchorPairContracts

namespace NPFormal.AnchorPairSizes

open SupportedArcs PairLocalDecision AnchorPairContracts

def permission {n : Nat} (anchor : Fin n) (m : Mask (Fin n)) : Adj n :=
  AnchorArcMask.permission anchor (fun v => (m v).1 = true) (fun v => (m v).2 = true)

theorem permission_false {n : Nat} (anchor : Fin n) (m : Mask (Fin n)) (u v : Fin n) :
    (!permission anchor m u v) = true ↔
      (u = anchor ∧ (m v).1 = false) ∨ (v = anchor ∧ (m u).2 = false) := by
  by_cases tail : u = anchor <;> by_cases head : v = anchor <;>
    simp [permission, AnchorArcMask.permission, tail, head]

theorem arc_count {n : Nat} (a : Adj n) (anchor : Fin n) (row : List (Fin n))
    (unique : row.Nodup) (sym : ∀ u v, a u v = a v u) (simple : ∀ u, a u u = false)
    (row_spec : ∀ v, v ∈ row ↔ a anchor v = true) (m : Mask (Fin n)) :
    (HamiltonianBounds.arcs (masked (permission anchor m) a)).length =
      2 * (FiniteGraphCounts.edges a).length -
        ((missingOut row m).length + (missingIn row m).length) := by
  let out := fun v : Fin n => (anchor,v)
  let into := fun u : Fin n => (u,anchor)
  let gone := (missingOut row m).map out ++ (missingIn row m).map into
  have off (v : Fin n) (mem : v ∈ row) : v ≠ anchor := by
    intro same
    have old := (row_spec v).mp mem
    simp [same, simple] at old
  have out_unique : ((missingOut row m).map out).Nodup := by
    change ((missingOut row m).map out).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact (unique.filter _).imp (fun ne eq => ne (congrArg Prod.snd eq))
  have in_unique : ((missingIn row m).map into).Nodup := by
    change ((missingIn row m).map into).Pairwise (· ≠ ·)
    rw [List.pairwise_map]
    exact (unique.filter _).imp (fun ne eq => ne (congrArg Prod.fst eq))
  have gone_unique : gone.Nodup := by
    change ((missingOut row m).map out ++ (missingIn row m).map into).Pairwise (· ≠ ·)
    rw [List.pairwise_append]
    refine ⟨out_unique, in_unique, ?_⟩
    intro o om e em eq
    obtain ⟨v,vm,rfl⟩ := List.mem_map.mp om
    obtain ⟨u,um,rfl⟩ := List.mem_map.mp em
    have mem : v ∈ row := (List.mem_filter.mp vm).1
    exact off v mem (congrArg Prod.snd eq)
  have recognized (e : Fin n × Fin n) :
      e ∈ (HamiltonianBounds.arcs a).filter (fun arc => !permission anchor m arc.1 arc.2) ↔ e ∈ gone := by
    obtain ⟨u,v⟩ := e
    rw [List.mem_filter, PairLocalSizes.arc_mem, permission_false]
    change _ ↔ (u,v) ∈ (missingOut row m).map out ++ (missingIn row m).map into
    rw [List.mem_append, List.mem_map, List.mem_map]
    constructor
    · rintro ⟨⟨_,edge⟩, isOut | isIn⟩
      · obtain ⟨rfl, rejected⟩ := isOut
        have inRow := (row_spec v).mpr edge
        exact Or.inl ⟨v, by simp [missingOut, inRow, rejected], rfl⟩
      · obtain ⟨rfl, rejected⟩ := isIn
        have inRow := (row_spec u).mpr (by rwa [sym])
        exact Or.inr ⟨u, by simp [missingIn, inRow, rejected], rfl⟩
    · rintro (⟨w,wm,eq⟩ | ⟨w,wm,eq⟩) <;> cases eq
      · have facts : v ∈ row ∧ (m v).1 = false := by simpa [missingOut] using wm
        exact ⟨⟨(off _ facts.1).symm, (row_spec v).mp facts.1⟩, Or.inl ⟨rfl,facts.2⟩⟩
      · have facts : u ∈ row ∧ (m u).2 = false := by simpa [missingIn] using wm
        exact ⟨⟨off _ facts.1, by rw [sym]; exact (row_spec u).mp facts.1⟩, Or.inr ⟨rfl,facts.2⟩⟩
  have size := AnchorArcMask.masked_size (permission anchor m) a gone gone_unique recognized
  rw [FiniteGraphCounts.doubled a sym, Nat.mul_comm] at size
  simpa only [gone, List.length_append, List.length_map] using size

theorem decision_lower {n : Nat} (a : Adj n) (anchor : Fin n) (row : List (Fin n))
    (unique : row.Nodup) (sym : ∀ u v, a u v = a v u) (simple : ∀ u, a u u = false)
    (row_spec : ∀ v, v ∈ row ↔ a anchor v = true) (m : Mask (Fin n)) (correct : Decision row m) :
    2 * (FiniteGraphCounts.edges a).length - 2 ≤
      (HamiltonianBounds.arcs (masked (permission anchor m) a)).length := by
  rw [arc_count a anchor row unique sym simple row_spec m]
  have atMost := decision_at_most_two_deletions row m unique correct
  omega

theorem strict_size {n : Nat} (a : Adj n) (anchor : Fin n) (row : List (Fin n))
    (unique : row.Nodup) (sym : ∀ u v, a u v = a v u) (simple : ∀ u, a u u = false)
    (row_spec : ∀ v, v ∈ row ↔ a anchor v = true) (m : Mask (Fin n))
    (room : 2 ≤ row.length) (correct : Strict row m) :
    (HamiltonianBounds.arcs (masked (permission anchor m) a)).length = 2 * (FiniteGraphCounts.edges a).length := by
  have full := strict_full row m unique room correct
  have out : missingOut row m = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v mem
    simp [full v mem]
  have into : missingIn row m = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v mem
    simp [full v mem]
  rw [arc_count a anchor row unique sym simple row_spec m, out, into]
  simp

end NPFormal.AnchorPairSizes
