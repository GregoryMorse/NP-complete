import HamiltonianRing

namespace NPFormal.HamiltonianTriple

open PermutationMatrix HamiltonianMatrix TraversalNeighbors

def Member {n : Nat} (u v w x : Fin n) : Prop :=
  x = u ∨ x = v ∨ x = w

theorem outside {n : Nat} (xs : List (Fin n)) (room : xs.length < n) :
    ∃ x : Fin n, x ∉ xs := by
  classical
  by_cases found : ∃ x : Fin n, x ∉ xs
  · exact found
  have covers (i : Fin n) : i ∈ xs := by
    by_cases included : i ∈ xs
    · exact included
    · exact (found ⟨i, included⟩).elim
  have bound := (List.nodup_finRange n).length_le_of_subset (fun x _ => covers x)
  rw [List.length_finRange] at bound
  omega

private theorem next_labels_injective {n : Nat} (large : 2 ≤ n) (p : Permutation n)
    (i j : Fin n) (equal : p.val (next i) = p.val (next j)) : i = j := by
  simpa only [previous_next large] using congrArg previous (p.property.1 _ _ equal)

theorem hits {n : Nat} (large : 3 ≤ n) (small : n ≤ 5) (p : Permutation n)
    (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    ∃ i, Member u v w (p.val i) ∧ Member u v w (p.val (next i)) := by
  classical
  apply Classical.byContradiction
  intro failed
  obtain ⟨i, first⟩ := p.property.2 u
  obtain ⟨j, second⟩ := p.property.2 v
  obtain ⟨k, third⟩ := p.property.2 w
  let x := p.val (next i)
  let y := p.val (next j)
  let z := p.val (next k)
  have noX : ¬ Member u v w x := fun nextIn => failed ⟨i, Or.inl first, nextIn⟩
  have noY : ¬ Member u v w y := fun nextIn => failed ⟨j, Or.inr (Or.inl second), nextIn⟩
  have noZ : ¬ Member u v w z := fun nextIn => failed ⟨k, Or.inr (Or.inr third), nextIn⟩
  have xh : x ≠ u ∧ x ≠ v ∧ x ≠ w := by simpa only [Member, not_or] using noX
  have yh : y ≠ u ∧ y ≠ v ∧ y ≠ w := by simpa only [Member, not_or] using noY
  have zh : z ≠ u ∧ z ≠ v ∧ z ≠ w := by simpa only [Member, not_or] using noZ
  have short : 2 ≤ n := by omega
  have xy : x ≠ y := fun eq => uv (first.symm.trans
    ((congrArg p.val (next_labels_injective short p i j eq)).trans second))
  have xz : x ≠ z := fun eq => uw (first.symm.trans
    ((congrArg p.val (next_labels_injective short p i k eq)).trans third))
  have yz : y ≠ z := fun eq => vw (second.symm.trans
    ((congrArg p.val (next_labels_injective short p j k eq)).trans third))
  have unique : ([u,v,w,x,y,z] : List (Fin n)).Nodup := by
    simp [uv, uw, vw, xh.1.symm, xh.2.1.symm, xh.2.2.symm,
      yh.1.symm, yh.2.1.symm, yh.2.2.symm, zh.1.symm, zh.2.1.symm, zh.2.2.symm, xy, xz, yz]
  have bound := unique.length_le_of_subset
    (l₂ := List.finRange n) (fun u _ => List.mem_finRange u)
  have atLeast : 6 ≤ n := by simpa only [List.length_finRange, List.length_cons, List.length_nil] using bound
  omega

theorem avoids {n : Nat} (large : 6 ≤ n) (u v w : Fin n) (uv : u ≠ v) (uw : u ≠ w) (vw : v ≠ w) :
    ∃ p : Permutation n, ∀ i, ¬ (Member u v w (p.val i) ∧ Member u v w (p.val (next i))) := by
  obtain ⟨x, nx⟩ := outside [u,v,w] (by
    simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨y, ny⟩ := outside [u,v,w,x] (by
    simp only [List.length_cons, List.length_nil]; omega)
  obtain ⟨z, nz⟩ := outside [u,v,w,x,y] (by
    simp only [List.length_cons, List.length_nil]; omega)
  have xh : x ≠ u ∧ x ≠ v ∧ x ≠ w := by simpa [not_or] using nx
  have yh : y ≠ u ∧ y ≠ v ∧ y ≠ w ∧ y ≠ x := by simpa [not_or] using ny
  have zh : z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ z ≠ x ∧ z ≠ y := by simpa [not_or] using nz
  have unique : ([u,x,v,y,w,z] : List (Fin n)).Nodup := by
    simp [uv, uw, vw, xh.1.symm, xh.2.1, xh.2.2,
      yh.1.symm, yh.2.1.symm, yh.2.2.1,
      yh.2.2.2.symm, zh.1.symm, zh.2.1.symm, zh.2.2.1.symm, zh.2.2.2.1.symm, zh.2.2.2.2.symm]
  let p := HamiltonianPrefix.order [u,x,v,y,w,z] unique
  obtain ⟨i, iu, ix⟩ := HamiltonianPrefix.order_consecutive [u,x,v,y,w,z] unique 0 (by simp)
  obtain ⟨j, jv, jy⟩ := HamiltonianPrefix.order_consecutive [u,x,v,y,w,z] unique 2 (by simp)
  obtain ⟨k, kw, kz⟩ := HamiltonianPrefix.order_consecutive [u,x,v,y,w,z] unique 4 (by simp)
  change p.val i = u at iu
  change p.val j = v at jv
  change p.val k = w at kw
  change p.val (next i) = x at ix
  change p.val (next j) = y at jy
  change p.val (next k) = z at kz
  refine ⟨p, ?_⟩
  intro t both
  rcases both.1 with same | same | same
  · have eq := p.property.1 _ _ (same.trans iu.symm)
    have h := both.2
    rw [eq, ix] at h
    exact nx (by simpa [Member] using h)
  · have eq := p.property.1 _ _ (same.trans jv.symm)
    have h := both.2
    rw [eq, jy] at h
    simp [Member, yh.1, yh.2.1, yh.2.2.1] at h
  · have eq := p.property.1 _ _ (same.trans kw.symm)
    have h := both.2
    rw [eq, kz] at h
    simp [Member, zh.1, zh.2.1, zh.2.2.1] at h

end NPFormal.HamiltonianTriple
