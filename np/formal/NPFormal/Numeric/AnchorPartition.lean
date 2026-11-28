import NPFormal.Numeric.AnchorCore
import NPFormal.PartitionSum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.AnchorPartition
open NumericILP PartitionCore

def data {n : Nat} (a : Fin n → Nat) (target shift : Nat) : List Nat :=
  (List.finRange (n+2)).map (AnchorCore.items a target shift)

def packed {n : Nat} (a : Fin n → Nat) (target shift : Nat) (feasible : target≤mass a)
    (positive : 0<shift) (weights : ∀ i,0<a i) : PartitionSum.Instance where
  n := n+2
  items := AnchorCore.items a target shift
  itemBits := UnsignedFields.field (data a target shift)
  itemBitsPositive := UnsignedFields.positive _
  itemsFit i := UnsignedFields.fits _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  itemsPositive := AnchorCore.positive_items a target shift feasible positive weights

def falsePartition : PartitionSum.Instance := ⟨1,fun _ => 1,1,by decide,fun _ => by decide,fun _ => by decide⟩

theorem false_rejects (w : Fin 1 → Bool) : truth falsePartition.items w≠true := by
  intro good
  have equation := ((truth_iff falsePartition.items w).mp good).2
  have first := ((truth_iff falsePartition.items w).mp good).1
  have equal : w=fun _ => false := by
    funext i
    have zero : i=0 := Fin.ext (by omega)
    subst i
    exact first
  rw [equal] at equation
  simp [falsePartition,weight,LinearPairs.naturalValue,mass,List.finRange_succ] at equation

def output (p : SumInstance) (weights : ∀ i,0<p.items i) : PartitionSum.Instance :=
  if feasible : p.target≤mass p.items then packed p.items p.target 1 feasible (by decide) weights
  else falsePartition

theorem output_good (p : SumInstance) (weights : ∀ i,0<p.items i) (feasible : p.target≤mass p.items) :
    output p weights=packed p.items p.target 1 feasible (by decide) weights := by simp [output,feasible]

theorem output_bad (p : SumInstance) (weights : ∀ i,0<p.items i) (bad : ¬p.target≤mass p.items) :
    output p weights=falsePartition := by simp [output,bad]

def sourceWitnesses (p : SumInstance) : WitnessEquiv (Solutions sumProblem p)
    {w : Fin p.n → Bool // weight p.items w=p.target} :=
  (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => by
    change decide (weight p.items w=p.target)=true ↔ weight p.items w=p.target
    exact ⟨of_decide_eq_true,decide_eq_true⟩)

def witnesses (p : SumInstance) (weights : ∀ i,0<p.items i) :
    WitnessEquiv (Solutions sumProblem p) (Solutions PartitionSum.problem (output p weights)) := by
  by_cases feasible : p.target≤mass p.items
  · rw [output_good p weights feasible]
    exact (sourceWitnesses p).trans (AnchorCore.witnesses p.items p.target 1 feasible (by decide))
  · rw [output_bad p weights feasible]
    exact FiniteResolution.empty
      (fun w => SumResolve.oversized_rejects p (by change mass p.items<p.target;omega) w.val w.property)
      (fun w => false_rejects w.val w.property)

theorem count_eq (p : SumInstance) (weights : ∀ i,0<p.items i) :
    CountCubes.count (truth (output p weights).items)=CountCubes.count (sumTruth p) := by
  have counted := count_of_equiv (truth (output p weights).items) (witnesses p weights)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (sumTruth p))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (sumTruth p))

theorem data_vector {n : Nat} (a : Fin n → Nat) (target shift : Nat) :
    data a target shift=(mass a+shift-target)::(target+shift)::((List.finRange n).map a) := by
  simp only [data,AnchorCore.items,List.finRange_succ,List.map_cons,List.map_map,
    Function.comp_def,Fin.cases_zero,Fin.cases_succ]

theorem bit_formula {n : Nat} (a : Fin n → Nat) (target shift : Nat) :
    UnsignedFields.field (data a target shift)=
      BinaryWidths.width (max (mass a+shift-target) (max (target+shift)
        (UnsignedFields.maximum ((List.finRange n).map a)))) := by
  rw [UnsignedFields.field_eq_width_maximum,data_vector]
  rfl

theorem parameters (p : SumInstance) (weights : ∀ i,0<p.items i) :
    (output p weights).n=(if p.target≤mass p.items then p.n+2 else 1) ∧
    (output p weights).itemBits=(if p.target≤mass p.items then
      BinaryWidths.width (max (mass p.items+1-p.target) (max (p.target+1)
        (UnsignedFields.maximum (SumNormalize.itemData p)))) else 1) := by
  by_cases feasible : p.target≤mass p.items
  · rw [output_good p weights feasible,ite_eq_left feasible,ite_eq_left feasible]
    exact ⟨rfl,bit_formula p.items p.target 1⟩
  · rw [output_bad p weights feasible,ite_eq_right feasible,ite_eq_right feasible]
    exact ⟨rfl,rfl⟩

theorem field_minimum {n : Nat} (a : Fin n → Nat) (target shift bits : Nat)
    (positive : 0<bits) (fit : ∀ i,AnchorCore.items a target shift i<2^bits) :
    UnsignedFields.field (data a target shift)≤bits := by
  apply UnsignedFields.minimum _ bits positive
  intro value member
  obtain ⟨i,_,same⟩ := List.mem_map.mp member
  subst value
  exact fit i

theorem shift_field_minimum {n : Nat} (a : Fin n → Nat) (target shift : Nat) (positive : 0<shift) :
    UnsignedFields.field (data a target 1)≤UnsignedFields.field (data a target shift) := by
  apply field_minimum _ _ _ _ (UnsignedFields.positive _)
  intro i
  exact Nat.lt_of_le_of_lt (AnchorCore.shift_minimum a target shift positive i)
    (UnsignedFields.fits _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))

theorem shift_payload_minimum {n : Nat} (a : Fin n → Nat) (target shift : Nat) (positive : 0<shift) :
    (n+2)*UnsignedFields.field (data a target 1)≤(n+2)*UnsignedFields.field (data a target shift) :=
  Nat.mul_le_mul_left (n+2) (shift_field_minimum a target shift positive)

theorem member_le_sum (xs : List Nat) : ∀ value∈xs,value≤xs.sum := by
  induction xs with
  | nil => intro value member;simp at member
  | cons head rest ih =>
    intro value member
    rcases List.mem_cons.mp member with same | later
    · subst value
      simp only [List.sum_cons]
      omega
    · have tail := ih value later
      simp only [List.sum_cons]
      omega

theorem item_bound (p : SumInstance) (feasible : p.target≤mass p.items) :
    ∀ i,AnchorCore.items p.items p.target 1 i≤mass p.items+1 := by
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change mass p.items+1-p.target≤mass p.items+1
    omega
  · refine Fin.cases ?_ (fun k => ?_) j
    · change p.target+1≤mass p.items+1
      omega
    · change p.items k≤mass p.items+1
      have value : p.items k≤mass p.items := by
        exact member_le_sum _ _ (List.mem_map.mpr ⟨k,List.mem_finRange _,rfl⟩)
      omega

theorem width_bound (p : SumInstance) (weights : ∀ i,0<p.items i) :
    (output p weights).itemBits≤p.n+p.itemBits+1 := by
  by_cases feasible : p.target≤mass p.items
  · rw [output_good p weights feasible]
    apply field_minimum _ _ _ _ (by omega)
    intro i
    have sourceMass := PartitionSum.mass_field_bound
      (⟨p.n,p.items,p.itemBits,p.itemBitsPositive,p.itemsFit,weights⟩ : PartitionSum.Instance)
    change mass p.items<2^(p.n+p.itemBits) at sourceMass
    have bounded := item_bound p feasible i
    have positivePower := Nat.two_pow_pos (p.n+p.itemBits)
    rw [Nat.pow_succ]
    omega
  · rw [output_bad p weights feasible]
    change 1≤p.n+p.itemBits+1
    omega

def payload (p : SumInstance) (weights : ∀ i,0<p.items i) : Nat :=
  (output p weights).n*(output p weights).itemBits

theorem payload_bound (p : SumInstance) (weights : ∀ i,0<p.items i) :
    payload p weights≤(p.n+2)*(p.n+p.itemBits+1) := by
  have variables : (output p weights).n≤p.n+2 := by
    rw [(parameters p weights).1]
    split <;> omega
  exact Nat.mul_le_mul variables (width_bound p weights)

theorem raw_count_factor (p : SumInstance) (weights : ∀ i,0<p.items i) :
    CountCubes.count (raw (output p weights).items)=CountCubes.count (sumTruth p)*2 := by
  have nonempty : 0<(output p weights).n := by
    rw [(parameters p weights).1]
    split <;> omega
  have phaseCount : CountCubes.count (raw (output p weights).items)=
      CountCubes.count (truth (output p weights).items)*2 := by
    generalize output p weights=q at nonempty ⊢
    rcases q with ⟨n,a,b,bPositive,fit,aPositive⟩
    cases n with
    | zero => change 0<0 at nonempty;omega
    | succ n => exact raw_count a
  rw [phaseCount,count_eq]

theorem raw_count_division (p : SumInstance) (weights : ∀ i,0<p.items i) :
    CountCubes.count (raw (output p weights).items)/2=CountCubes.count (sumTruth p) := by
  rw [raw_count_factor]
  omega

theorem zero_shift_decision_counterexample :
    CountCubes.count (fun w : Fin 1 → Bool => decide (weight (fun _ => 2) w=1))=0 ∧
    CountCubes.count (truth (AnchorCore.items (fun _ : Fin 1 => 2) 1 0))=1 := by decide

theorem false_variables_minimum (q : PartitionSum.Instance)
    (rejects : ∀ w,truth q.items w≠true) : 1≤q.n := by
  rcases q with ⟨n,a,b,bPositive,fit,aPositive⟩
  cases n with
  | zero =>
    have bad := rejects Fin.elim0
    have good : truth a Fin.elim0=true := by rfl
    exact False.elim (bad good)
  | succ n => change 1≤n+1;omega

theorem false_format_minimum (q : PartitionSum.Instance)
    (rejects : ∀ w,truth q.items w≠true) :
    falsePartition.n≤q.n ∧ falsePartition.itemBits≤q.itemBits ∧
    falsePartition.n*falsePartition.itemBits≤q.n*q.itemBits := by
  have variables := false_variables_minimum q rejects
  have bits : 1≤q.itemBits := q.itemBitsPositive
  exact ⟨variables,bits,Nat.mul_le_mul variables bits⟩

end NPFormal.AnchorPartition
