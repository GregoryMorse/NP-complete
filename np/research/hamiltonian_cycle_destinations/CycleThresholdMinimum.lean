import SpanningLongestCycle

set_option autoImplicit false

namespace NPFormal.CycleThresholdMinimum

open HamiltonianMatrix PermutationMatrix SpanningLongestCycle

private def cycleWithIsolate (m : Nat) : HamiltonianEncoding.Instance :=
  ⟨m+4,false,fun u v =>
    decide (u.val < m+3 ∧ v.val < m+3 ∧
      ((u.val+1)%(m+3) = v.val ∨ (v.val+1)%(m+3) = u.val))⟩

private theorem isolate_symmetric (m : Nat) (u v : Fin (m+4)) :
    (cycleWithIsolate m).adjacent u v = (cycleWithIsolate m).adjacent v u := by
  simp only [cycleWithIsolate, and_comm, and_left_comm, and_assoc, or_comm]

private theorem isolate_loopless (m : Nat) (u : Fin (m+4)) :
    (cycleWithIsolate m).adjacent u u = false := by
  change decide (u.val < m+3 ∧ u.val < m+3 ∧
    ((u.val+1)%(m+3) = u.val ∨ (u.val+1)%(m+3) = u.val)) = false
  by_cases inside : u.val < m+3
  · let i : Fin (m+3) := ⟨u.val,inside⟩
    have different : (u.val+1)%(m+3) ≠ u.val :=
      fun equal => next_ne (by omega) i (Fin.ext equal)
    simp [different]
  · simp [inside]

private theorem no_span (m : Nat) :
    ¬Nonempty (Solutions HamiltonianEncoding.problem (cycleWithIsolate m)) := by
  rintro ⟨w⟩
  have size : (if (cycleWithIsolate m).directed then 2 else 3) ≤ (cycleWithIsolate m).n := by
    change 3 ≤ m+4
    omega
  let valid := (HamiltonianEncoding.sourceWitnesses (cycleWithIsolate m) size).encode w
  obtain ⟨i,hit⟩ := valid.val.property.2 (Fin.last (m+3))
  have visit := valid.property.2.1 i
  have label : (valid.val.val i).val = m+3 := congrArg (fun v : Fin (m+4) => v.val) hit
  change decide ((valid.val.val i).val < m+3 ∧ _) = true at visit
  have impossible := (of_decide_eq_true visit).1
  rw [label] at impossible
  exact Nat.lt_irrefl _ impossible

private def shorter (m threshold : Nat) (room : threshold ≤ m+3) :
    Solutions problem ⟨m+4,(cycleWithIsolate m).adjacent,threshold⟩ := by
  have large : 3 ≤ m+3 := by omega
  refine ⟨⟨m+3,Fin.castSucc⟩,large,room,by change m+3 ≤ m+4; omega,?_,?_,?_⟩
  · intro i j same
    exact Fin.ext (congrArg (fun u : Fin (m+4) => u.val) same)
  · intro i
    exact decide_eq_true ⟨i.isLt,(next i).isLt,Or.inl rfl⟩
  · refine ⟨fun i => Nat.zero_le _,?_⟩
    change 1 < m+3-1
    omega

private def ring (m : Nat) : HamiltonianEncoding.Instance :=
  ⟨m+4,false,fun u v => decide (next u = v ∨ next v = u)⟩

private theorem ring_symmetric (m : Nat) (u v : Fin (m+4)) :
    (ring m).adjacent u v = (ring m).adjacent v u := by simp only [ring,or_comm]

private theorem ring_loopless (m : Nat) (u : Fin (m+4)) :
    (ring m).adjacent u u = false := by
  change decide (next u = u ∨ next u = u) = false
  simp [next_ne (by omega : 2 ≤ m+4) u]

private def full (m : Nat) : Solutions HamiltonianEncoding.problem (ring m) := by
  have size : (if (ring m).directed then 2 else 3) ≤ (ring m).n := by
    change 3 ≤ m+4
    omega
  refine (HamiltonianEncoding.sourceWitnesses (ring m) size).decode
    ⟨⟨id,fun _ _ same => same,fun v => ⟨v,rfl⟩⟩,rfl,?_,?_⟩
  · intro i
    change decide (next i = next i ∨ next (next i) = i) = true
    exact decide_eq_true (Or.inl rfl)
  · intro _
    change 1 < m+4-1
    omega

/-- Uniform graph-preserving, order-only thresholds are forced for
graphs with at least four vertices, even under decision correctness. -/
theorem threshold_forced (m threshold : Nat)
    (preserves : ∀ g : HamiltonianEncoding.Instance, g.n = m+4 → g.directed = false →
      (∀ u v, g.adjacent u v = g.adjacent v u) → (∀ u, g.adjacent u u = false) →
      (Nonempty (Solutions HamiltonianEncoding.problem g) ↔
        Nonempty (Solutions problem ⟨g.n,g.adjacent,threshold⟩))) : threshold = m+4 := by
  have upper : threshold ≤ m+4 := by
    obtain ⟨w⟩ := (preserves (ring m) rfl rfl (ring_symmetric m) (ring_loopless m)).mp ⟨full m⟩
    obtain ⟨_,lower,upper,_⟩ := w.property
    exact Nat.le_trans lower upper
  by_cases low : threshold < m+4
  · have same := preserves (cycleWithIsolate m) rfl rfl (isolate_symmetric m) (isolate_loopless m)
    exact (no_span m (same.mpr ⟨shorter m threshold (by omega)⟩)).elim
  · omega

end NPFormal.CycleThresholdMinimum
