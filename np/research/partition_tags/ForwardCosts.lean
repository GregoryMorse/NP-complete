import PartitionForward
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ForwardCosts
open PartitionCore NumericILP PartitionForward

theorem expanded_feasible (p : SumInstance) (feasible : p.target≤mass p.items) :
    (ZeroSum.output p).target≤mass (ZeroSum.output p).items := by
  rw [ZeroSum.mass_formula,(ZeroSum.parameters p).2.1]
  omega

theorem positive_reference_bound (p : SumInstance) (weights : ∀ i,0<p.items i)
    (feasible : p.target≤mass p.items) :
    payload (positive p weights).destination≤payload (AnchorPartition.output p weights) := by
  by_cases low : 2*p.target<mass p.items
  · simp only [positive,dite_eq_left low]
    rw [AnchorPartition.output_good p weights feasible]
    simpa only [payload,SingleAnchor.lowOutput,SingleAnchor.pack,SingleAnchor.lowItems,
      AnchorPartition.packed,List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,
      Fin.cases_zero,Fin.cases_succ] using Nat.le_of_lt (SingleAnchor.low_payload_strict p.items p.target)
  · by_cases high : mass p.items<2*p.target
    · simp only [positive,dite_eq_right low,dite_eq_left high]
      rw [AnchorPartition.output_good p weights feasible]
      simpa only [payload,SingleAnchor.highOutput,SingleAnchor.pack,SingleAnchor.highItems,
        AnchorPartition.packed,List.finRange_succ,List.map_cons,List.map_map,Function.comp_def,
        Fin.cases_zero,Fin.cases_succ] using Nat.le_of_lt (SingleAnchor.high_payload_strict p.items p.target feasible)
    · simp only [positive,dite_eq_right low,dite_eq_right high]
      exact ReductionChoice.prefer_left (P:=sumProblem) (Q:=PartitionSum.problem) (input:=p) payload _ _

def budget (p : SumInstance) : Nat := (2*p.n+2)*(4*p.n+p.itemBits+p.targetBits+2)

theorem budget_positive (p : SumInstance) : 1≤budget p := by
  exact Nat.mul_le_mul (by omega : 1≤2*p.n+2) (by omega : 1≤4*p.n+p.itemBits+p.targetBits+2)

theorem expanded_payload_bound (p : SumInstance) (feasible : p.target≤mass p.items) :
    payload (expanded p).destination≤budget p := by
  have selected := positive_reference_bound (ZeroSum.output p) (ZeroSum.positive_items p) (expanded_feasible p feasible)
  have reference := AnchorPartition.payload_bound (ZeroSum.output p) (ZeroSum.positive_items p)
  have variables : (ZeroSum.output p).n+2≤2*p.n+2 := by
    rw [(ZeroSum.parameters p).1]
    have := ZeroSum.zeros_le p
    omega
  have fields : (ZeroSum.output p).n+(ZeroSum.output p).itemBits+1≤4*p.n+p.itemBits+p.targetBits+2 := by
    rw [(ZeroSum.parameters p).1]
    have zeros := ZeroSum.zeros_le p
    have bits := (ZeroBounds.fields_bound p).1
    unfold ZeroBounds.exponent at bits
    omega
  exact Nat.le_trans selected (Nat.le_trans reference (Nat.mul_le_mul variables fields))

theorem polynomial_payload (p : SumInstance) : payload (output p)≤budget p := by
  by_cases large : mass p.items<p.target
  · simp only [output,candidate,dite_eq_left large]
    exact budget_positive p
  · by_cases empty : p.n=0 ∧ p.target=0
    · simp only [output,candidate,dite_eq_right large,dite_eq_left empty]
      exact Nat.zero_le _
    · simp only [output,candidate,dite_eq_right large,dite_eq_right empty]
      exact expanded_payload_bound p (by omega)

end NPFormal.ForwardCosts
