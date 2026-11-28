import NPFormal.Numeric.PartitionPolicy
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionVectors
open PartitionCore NumericILP ReductionChoice

/-- Equal positive item counts turn payload comparison into field comparison. -/
theorem scaled_choice (n a b : Nat) (positive : 0<n) :
    (if n*a≤n*b then a else b)=min a b := by
  by_cases order : a≤b
  · rw [ite_eq_left (Nat.mul_le_mul_left n order),Nat.min_eq_left order]
  · have smaller : b<a := Nat.lt_of_not_ge order
    have strict := Nat.mul_lt_mul_of_pos_left smaller positive
    rw [ite_eq_right (Nat.not_le_of_gt strict),Nat.min_eq_right (Nat.le_of_lt smaller)]

theorem chosen_parameters (p : SumInstance) (a b : Candidate sumProblem PartitionSum.problem p)
    (n : Nat) (positive : 0<n) (left : a.destination.n=n) (right : b.destination.n=n) :
    (prefer PartitionForward.payload a b).destination.n=n ∧
    (prefer PartitionForward.payload a b).destination.itemBits=min a.destination.itemBits b.destination.itemBits := by
  constructor
  · unfold prefer
    split <;> assumption
  · unfold prefer PartitionForward.payload
    simp only [left,right]
    have same := scaled_choice n a.destination.itemBits b.destination.itemBits positive
    split
    · rename_i order
      simpa only [ite_eq_left order] using same
    · rename_i order
      simpa only [ite_eq_right order] using same

def shapeN (n total target : Nat) : Nat :=
  if 2*target<total then n+1 else if total<2*target then n+1 else n+2

def shapeBits (total target largest : Nat) : Nat :=
  if 2*target<total then BinaryWidths.width (max (total-2*target) largest)
  else if total<2*target then BinaryWidths.width (max (2*target-total) largest)
  else min (BinaryWidths.width (max (total+1-target) (max (target+1) largest)))
    (BinaryWidths.width (max 1 (2*largest)))

theorem positive_parameters (p : SumInstance) (weights : ∀ i,0<p.items i) :
    (PartitionForward.positive p weights).destination.n=shapeN p.n (mass p.items) p.target ∧
    (PartitionForward.positive p weights).destination.itemBits=
      shapeBits (mass p.items) p.target (UnsignedFields.maximum (SumNormalize.itemData p)) := by
  by_cases low : 2*p.target<mass p.items
  · simp only [PartitionForward.positive,dite_eq_left low,shapeN,shapeBits,ite_eq_left low]
    exact SingleAnchor.packed_cons_parameters p.items (mass p.items-2*p.target) _
  · by_cases high : mass p.items<2*p.target
    · simp only [PartitionForward.positive,dite_eq_right low,dite_eq_left high,
        shapeN,shapeBits,ite_eq_right low,ite_eq_left high]
      exact SingleAnchor.packed_cons_parameters p.items (2*p.target-mass p.items) _
    · have balanced : mass p.items=2*p.target := by omega
      have feasible : p.target≤mass p.items := by omega
      have reference := AnchorPartition.parameters p weights
      have parity := BalancedMarkers.parameters p weights 2 (by decide)
      let a : Candidate sumProblem PartitionSum.problem p :=
        ⟨AnchorPartition.output p weights,AnchorPartition.witnesses p weights⟩
      let b : Candidate sumProblem PartitionSum.problem p :=
        ⟨BalancedMarkers.output p weights 2 (by decide),
          BalancedMarkers.witnesses p weights 2 (by decide) balanced⟩
      have left : a.destination.n=p.n+2 := by simpa only [a,ite_eq_left feasible] using reference.1
      have right : b.destination.n=p.n+2 := parity.1
      have chosen := chosen_parameters p a b (p.n+2) (by omega) left right
      simp only [PartitionForward.positive,dite_eq_right low,dite_eq_right high,
        shapeN,shapeBits,ite_eq_right low,ite_eq_right high]
      refine ⟨chosen.1,?_⟩
      rw [chosen.2]
      change min (AnchorPartition.output p weights).itemBits
        (BalancedMarkers.output p weights 2 (by decide)).itemBits=_
      rw [reference.2,ite_eq_left feasible,parity.2.2]

def expandedMaximum (p : SumInstance) : Nat :=
  max (UnsignedFields.maximum (SumNormalize.itemData p))
    (if ZeroSum.zeroCount p=0 then 0 else ZeroSum.base p*2^(ZeroSum.zeroCount p-1))

def expandedN (p : SumInstance) : Nat :=
  shapeN (p.n+ZeroSum.zeroCount p) (mass p.items+2*ZeroSum.tagMass p) (p.target+ZeroSum.tagMass p)

def expandedBits (p : SumInstance) : Nat :=
  shapeBits (mass p.items+2*ZeroSum.tagMass p) (p.target+ZeroSum.tagMass p) (expandedMaximum p)

theorem expanded_parameters (p : SumInstance) :
    (PartitionForward.expanded p).destination.n=expandedN p ∧
    (PartitionForward.expanded p).destination.itemBits=expandedBits p := by
  have positive := positive_parameters (ZeroSum.output p) (ZeroSum.positive_items p)
  simpa only [PartitionForward.expanded,(ZeroSum.parameters p).1,(ZeroSum.parameters p).2.1,
    ZeroSum.mass_formula,PartitionPolicy.expanded_maximum,expandedN,expandedBits,expandedMaximum] using positive

def baseVector (p : SumInstance) : Nat × Nat :=
  if mass p.items<p.target then (1,1)
  else if p.n=0 ∧ p.target=0 then (0,1)
  else (expandedN p,expandedBits p)

theorem base_parameters (p : SumInstance) :
    (PartitionForward.output p).n=(baseVector p).1 ∧
    (PartitionForward.output p).itemBits=(baseVector p).2 := by
  unfold PartitionForward.output PartitionForward.candidate baseVector
  split
  · exact ⟨rfl,rfl⟩
  · split
    · exact ⟨rfl,rfl⟩
    · exact expanded_parameters p

def vector (p : SumInstance) : Nat × Nat :=
  if p.n=3 ∧ p.target=0 ∧ ∀ i,p.items i=0 then (7,2) else baseVector p

theorem parameters (p : SumInstance) :
    (PartitionPolicy.output p).n=(vector p).1 ∧
    (PartitionPolicy.output p).itemBits=(vector p).2 := by
  by_cases free : p.n=3 ∧ p.target=0 ∧ ∀ i,p.items i=0
  · simp only [vector,ite_eq_left free]
    exact ⟨(PartitionPolicy.free_parameters p free.1 free.2.1 free.2.2).1,
      (PartitionPolicy.free_parameters p free.1 free.2.1 free.2.2).2.1⟩
  · rw [PartitionPolicy.fallback p free]
    simpa only [vector,ite_eq_right free] using base_parameters p

theorem payload (p : SumInstance) :
    PartitionForward.payload (PartitionPolicy.output p)=(vector p).1*(vector p).2 := by
  simp only [PartitionForward.payload,(parameters p).1,(parameters p).2]

end NPFormal.PartitionVectors
