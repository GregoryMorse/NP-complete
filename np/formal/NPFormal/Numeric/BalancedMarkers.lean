import NPFormal.Numeric.ArithmeticScale
import NPFormal.Numeric.SingleAnchor
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BalancedMarkers
open PartitionCore NumericILP

def output (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d) :
    PartitionSum.Instance := SingleAnchor.pack (MarkerFrame.items (ArithmeticScale.scaled p.items d) 1 1)
  (MarkerFrame.positive_items _ 1 1 (by decide) (by decide)
    (fun i => Nat.mul_pos (by omega) (weights i)))

theorem balance_scaled (p : SumInstance) (d : Nat) (balanced : mass p.items=2*p.target) :
    1+1+mass (ArithmeticScale.scaled p.items d)=2*(1+d*p.target) := by
  rw [ArithmeticScale.mass_scaled,balanced,Nat.mul_left_comm d 2 p.target]
  omega

def witnesses (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d)
    (balanced : mass p.items=2*p.target) :
    WitnessEquiv (Solutions sumProblem p) (Solutions PartitionSum.problem (output p weights d large)) :=
  (AnchorPartition.sourceWitnesses p).trans
    ((ArithmeticScale.witnesses p.items p.target d (by omega)).trans
      (MarkerFrame.witnesses (ArithmeticScale.scaled p.items d) (d*p.target) 1 1
        (balance_scaled p d balanced) (fun w => by
          simpa only [Nat.add_comm] using ArithmeticScale.scaled_gap p.items p.target d large w)))

theorem count_eq (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d)
    (balanced : mass p.items=2*p.target) :
    CountCubes.count (truth (output p weights d large).items)=CountCubes.count (sumTruth p) := by
  have counted := count_of_equiv (truth (output p weights d large).items) (witnesses p weights d large balanced)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (sumTruth p))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (sumTruth p))

theorem raw_count_factor (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d)
    (balanced : mass p.items=2*p.target) :
    CountCubes.count (raw (output p weights d large).items)=CountCubes.count (sumTruth p)*2 :=
  (raw_count (MarkerFrame.items (ArithmeticScale.scaled p.items d) 1 1)).trans
    (congrArg (fun k => k*2) (count_eq p weights d large balanced))

theorem raw_count_division (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d)
    (balanced : mass p.items=2*p.target) :
    CountCubes.count (raw (output p weights d large).items)/2=CountCubes.count (sumTruth p) := by
  rw [raw_count_factor p weights d large balanced]
  omega

theorem parameters (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d) :
    (output p weights d large).n=p.n+2 ∧
    ((List.finRange (output p weights d large).n).map (output p weights d large).items)=
      1::1::((SumNormalize.itemData p).map (fun x => d*x)) ∧
    (output p weights d large).itemBits=BinaryWidths.width
      (max 1 (d*UnsignedFields.maximum (SumNormalize.itemData p))) := by
  have map_eq : (List.finRange p.n).map (ArithmeticScale.scaled p.items d)=
      (SumNormalize.itemData p).map (fun x => d*x) := by
    simp only [SumNormalize.itemData,List.map_map,Function.comp_def]
    rfl
  refine ⟨rfl,?_,?_⟩
  · change ((List.finRange (p.n+2)).map (MarkerFrame.items (ArithmeticScale.scaled p.items d) 1 1))=_
    rw [MarkerFrame.data_vector,map_eq]
  · change UnsignedFields.field ((List.finRange (p.n+2)).map
      (MarkerFrame.items (ArithmeticScale.scaled p.items d) 1 1))=_
    rw [UnsignedFields.field_eq_width_maximum,MarkerFrame.data_vector,map_eq]
    change BinaryWidths.width (max 1 (max 1 (UnsignedFields.maximum
      ((SumNormalize.itemData p).map (fun x => d*x)))))=_
    rw [ArithmeticScale.maximum_scaled,← Nat.max_assoc,Nat.max_self]

def payload (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d) : Nat :=
  (output p weights d large).n*(output p weights d large).itemBits

theorem payload_vector (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d) :
    payload p weights d large=(p.n+2)*BinaryWidths.width
      (max 1 (d*UnsignedFields.maximum (SumNormalize.itemData p))) := by
  simp only [payload,(parameters p weights d large).1,(parameters p weights d large).2.2]

theorem fields_minimum (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d)
    (bits : Nat) (positive : 0<bits) (fit : ∀ i,(output p weights d large).items i<2^bits) :
    (output p weights d large).itemBits≤bits := SingleAnchor.field_minimum _ _ bits positive fit

theorem dilation_minimum (p : SumInstance) (weights : ∀ i,0<p.items i) (d : Nat) (large : 2≤d) :
    (output p weights 2 (by decide)).itemBits≤(output p weights d large).itemBits ∧
      payload p weights 2 (by decide)≤payload p weights d large := by
  have order : ∀ i,(output p weights 2 (by decide)).items i≤(output p weights d large).items i := by
    intro i
    refine Fin.cases (Nat.le_refl 1) (fun j => ?_) i
    refine Fin.cases (Nat.le_refl 1) (fun k => ?_) j
    exact Nat.mul_le_mul_right (p.items k) large
  have fields := fields_minimum p weights 2 (by decide) _ (output p weights d large).itemBitsPositive
    (fun i => Nat.lt_of_le_of_lt (order i) ((output p weights d large).itemsFit i))
  exact ⟨fields,Nat.mul_le_mul_left (p.n+2) fields⟩

theorem binary_width_bound (p : SumInstance) (weights : ∀ i,0<p.items i) :
    (output p weights 2 (by decide)).itemBits≤p.itemBits+1 := by
  apply fields_minimum p weights 2 (by decide) _ (by omega)
  intro i
  have power := Nat.two_pow_pos p.itemBits
  refine Fin.cases ?_ (fun j => ?_) i
  · change 1<2^(p.itemBits+1)
    rw [Nat.pow_succ]
    omega
  · refine Fin.cases ?_ (fun k => ?_) j
    · change 1<2^(p.itemBits+1)
      rw [Nat.pow_succ]
      omega
    · change 2*p.items k<2^(p.itemBits+1)
      have bound := Nat.mul_lt_mul_of_pos_left (p.itemsFit k) (by decide : 0<2)
      simpa only [Nat.pow_succ,Nat.mul_comm] using bound

theorem binary_payload_bound (p : SumInstance) (weights : ∀ i,0<p.items i) :
    payload p weights 2 (by decide)≤(p.n+2)*(p.itemBits+1) :=
  Nat.mul_le_mul_left (p.n+2) (binary_width_bound p weights)

def unscaled (p : SumInstance) (weights : ∀ i,0<p.items i) : PartitionSum.Instance :=
  SingleAnchor.pack (MarkerFrame.items p.items 1 1)
    (MarkerFrame.positive_items _ 1 1 (by decide) (by decide) weights)

theorem unscaled_count (p : SumInstance) (weights : ∀ i,0<p.items i) (balanced : mass p.items=2*p.target) :
    CountCubes.count (truth (unscaled p weights).items)=CountCubes.count (sumTruth p)+
      CountCubes.count (fun w => decide (weight p.items w=p.target+1)) := by
  change CountCubes.count (truth (MarkerFrame.items p.items 1 1))=
    CountCubes.count (fun w => decide (weight p.items w=p.target))+
      CountCubes.count (fun w => decide (weight p.items w=p.target+1))
  have frame := MarkerFrame.count_law p.items p.target 1 1 (by omega)
  simpa only [Nat.add_comm] using frame

def gapWitnesses (p : SumInstance) (weights : ∀ i,0<p.items i) (balanced : mass p.items=2*p.target)
    (gap : ∀ w,weight p.items w≠p.target+1) :
    WitnessEquiv (Solutions sumProblem p) (Solutions PartitionSum.problem (unscaled p weights)) :=
  (AnchorPartition.sourceWitnesses p).trans
    (MarkerFrame.witnesses p.items p.target 1 1 (by omega)
      (fun w => by simpa only [Nat.add_comm] using gap w))

theorem unscaled_exact_iff (p : SumInstance) (weights : ∀ i,0<p.items i) (balanced : mass p.items=2*p.target) :
    CountCubes.count (truth (unscaled p weights).items)=CountCubes.count (sumTruth p) ↔
      ∀ w,weight p.items w≠p.target+1 := by
  change CountCubes.count (truth (MarkerFrame.items p.items 1 1))=
    CountCubes.count (fun w => decide (weight p.items w=p.target)) ↔ _
  simpa only [Nat.add_comm] using MarkerFrame.exact_count_iff_gap p.items p.target 1 1 (by omega)

end NPFormal.BalancedMarkers
