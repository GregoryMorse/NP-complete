import SpanningLongestPath

namespace NPFormal.SpanningThresholdMinimum

open SpanningLongestPath

private def prefixGraph (m : Nat) : HamiltonianEncoding.Instance :=
  ⟨m+2,false,fun u v =>
    decide (u.val < m+1 ∧ v.val < m+1 ∧ (u.val+1=v.val ∨ v.val+1=u.val))⟩

private theorem no_span (m : Nat) :
    ¬Nonempty (Solutions PathCycleSemantics.problem (prefixGraph m)) := by
  rintro ⟨w⟩
  obtain ⟨i, hit⟩ := w.val.property.2 (Fin.last (m+1))
  have hitValue : (w.val.val i).val = m+1 := congrArg Fin.val hit
  have bound : i.val < m+2 := i.isLt
  by_cases after : i.val+1 < m+2
  · let j : Fin (m+2) := ⟨i.val+1,after⟩
    have step := w.property.1 i j rfl
    change (decide ((w.val.val i).val < m+1 ∧ _)) = true at step
    exact (Nat.lt_irrefl _ (hitValue ▸ (of_decide_eq_true step).1)).elim
  · let j : Fin (m+2) := ⟨i.val-1, by omega⟩
    have step := w.property.1 j i (by change i.val=i.val-1+1; omega)
    change (decide (_ ∧ (w.val.val i).val < m+1 ∧ _)) = true at step
    exact (Nat.lt_irrefl _ (hitValue ▸ (of_decide_eq_true step).2.1)).elim

private def shorter (m threshold : Nat) (room : threshold ≤ m+1) :
    Solutions problem ⟨m+2,(prefixGraph m).adjacent,threshold⟩ := by
  refine ⟨⟨m+1,Fin.castSucc⟩,room,by change m+1≤m+2; omega,?_,?_,?_⟩
  · intro i j same
    exact Fin.ext (congrArg (fun u : Fin (m+2) => u.val) same)
  · intro i j next
    exact decide_eq_true ⟨i.isLt,j.isLt,Or.inl next.symm⟩
  · intro i j first final enough
    change i.val < j.val
    omega

private def chain (m : Nat) : HamiltonianEncoding.Instance :=
  ⟨m+2,false,fun u v => decide (u.val+1=v.val ∨ v.val+1=u.val)⟩

private def chainPath (m : Nat) : Solutions PathCycleSemantics.problem (chain m) := by
  refine ⟨⟨id,fun _ _ same => same,fun v => ⟨v,rfl⟩⟩,?_,?_⟩
  · intro i j next
    exact decide_eq_true (Or.inl next.symm)
  · intro _ i j first final enough
    change i.val < j.val
    have positive : 2 ≤ m+2 := by omega
    omega

/-- Every fixed threshold depending only on the order that is decision-correct
on all undirected input graphs has to use the spanning threshold at orders at least two. -/
theorem threshold_forced (m threshold : Nat)
    (preserves : ∀ g : HamiltonianEncoding.Instance, g.n = m+2 → g.directed = false →
      (Nonempty (Solutions PathCycleSemantics.problem g) ↔
        Nonempty (Solutions problem ⟨g.n,g.adjacent,threshold⟩))) : threshold = m+2 := by
  have upper : threshold ≤ m+2 := by
    obtain ⟨w⟩ := (preserves (chain m) rfl rfl).mp ⟨chainPath m⟩
    exact Nat.le_trans w.property.1 w.property.2.1
  by_cases low : threshold < m+2
  · exact (no_span m ((preserves (prefixGraph m) rfl rfl).mpr ⟨shorter m threshold (by omega)⟩)).elim
  · omega

end NPFormal.SpanningThresholdMinimum
