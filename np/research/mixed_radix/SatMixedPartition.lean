import SatMixedSumBounds
import MixedRadixBounds
import NPFormal.Numeric.SatSubsetCosts
import NPFormal.Numeric.PartitionVectors
import NPFormal.Numeric.PositivePartitionCodec
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatMixedPartition
open PositionalDigits SatMixedSum
open SatSubsetSum (m Digit digitIndex)
open SatDigitWitnesses (width assignment)
open PartitionCore (mass)
open MixedRadixBounds

abbrev tape {p : CNF} (f : Digit p → Nat) : Fin (m p+p.n) → Nat := f ∘ (digitIndex p).decode

def totalDigit (p : CNF) (capacity : Fin (m p) → Nat) : Digit p → Nat
  | .inl j => widthAt p j+(capacity j-1)
  | .inr _ => 2

def anchorDigit (p : CNF) (capacity : Fin (m p) → Nat) : Digit p → Nat
  | .inl j => capacity j+1-widthAt p j
  | .inr _ => 0

abbrev mixCap (p : CNF) (j : Fin (m p)) := cap (widthAt p j)
abbrev uniformCap (p : CNF) (_ : Fin (m p)) := cap (width p)

theorem mixed_total (p : CNF) :
    mass (output p).items = MixedRadix.value (tape (radix p)) (tape (totalDigit p (mixCap p))) := by
  rw [mass_true]
  change PartitionCore.weight (fun i => MixedRadix.value (tape (radix p))
    (tape (digits p ((itemIndex p).decode i)))) (fun _ => true)=_
  rw [MixedSelectedSums.weight]
  apply congrArg (MixedRadix.value (tape (radix p)))
  funext i
  change digitTotal p (fun _ => true) ((digitIndex p).decode i)=totalDigit p (mixCap p) ((digitIndex p).decode i)
  cases (digitIndex p).decode i with
  | inl j => exact SatMixedSumBounds.all_selected_clause p j
  | inr j => rw [choice_digit]; rfl

theorem uniform_total (p : CNF) :
    mass (SatSubsetSum.output p).items =
      MixedRadix.value (fun _ => base (width p)) (tape (totalDigit p (uniformCap p))) := by
  rw [mass_true]
  change PartitionCore.weight (fun i => UnsignedRadix.value (base (width p))
    (tape (SatSubsetSum.digits p ((SatSubsetSum.itemIndex p).decode i)))) (fun _ => true)=_
  rw [UnsignedRadix.weight,MixedRadix.uniform]
  apply congrArg (UnsignedRadix.value (base (width p)))
  funext i
  change SatSubsetSum.digitTotal p (fun _ => true) ((digitIndex p).decode i)=
    totalDigit p (uniformCap p) ((digitIndex p).decode i)
  cases (digitIndex p).decode i with
  | inl j =>
    rw [SatSubsetSum.clause_digit]
    simp [SatDigitWitnesses.selectedCount,SatSubsetSum.readLayout,SatMixedSumBounds.all_true_bits,
      cap,widthAt,totalDigit,uniformCap]
  | inr j => rw [SatSubsetSum.choice_digit]; rfl

theorem last_choice_lt (p : CNF) (r wanted high : Digit p → Nat) (live : 0<p.n)
    (fits : ∀ j,wanted j<r j) (choice : ∀ i,wanted (.inr i)<high (.inr i)) :
    MixedRadix.value (tape r) (tape wanted)<MixedRadix.value (tape r) (tape high) := by
  let e := digitIndex p
  let i : Fin p.n := ⟨p.n-1,by omega⟩
  let last := e.encode (.inr i)
  have compare : (tape wanted) last<(tape high) last := by
    change wanted (e.decode (e.encode (.inr i)))<high (e.decode (e.encode (.inr i)))
    rw [e.decode_encode]
    exact choice i
  have pos : last.val+1=m p+p.n := by
    change ((digitIndex p).encode (.inr i)).val+1=_
    rw [SatSubsetSum.choice_position]
    change m p+(p.n-1)+1=_
    omega
  exact last_lt_at _ _ _ last pos (fun j => fits (e.decode j)) compare

theorem anchor_eq (p : CNF) (r wanted : Digit p → Nat) (c : Fin (m p) → Nat)
    (targetClause : ∀ j,wanted (.inl j)=c j) (targetChoice : ∀ i,wanted (.inr i)=1)
    (contains : ∀ j,widthAt p j≤c j) (positive : ∀ j,0<c j) :
    2*MixedRadix.value (tape r) (tape wanted) =
      MixedRadix.value (tape r) (tape (totalDigit p c))+
      MixedRadix.value (tape r) (tape (anchorDigit p c)) := by
  apply twice_eq
  intro i
  change wanted ((digitIndex p).decode i)+wanted ((digitIndex p).decode i) =
    totalDigit p c ((digitIndex p).decode i)+anchorDigit p c ((digitIndex p).decode i)
  cases (digitIndex p).decode i with
  | inl j =>
    rw [targetClause]
    have enough := contains j
    have pos := positive j
    change c j+c j=widthAt p j+(c j-1)+(c j+1-widthAt p j)
    omega
  | inr j => rw [targetChoice]; rfl

theorem anchor_positive (p : CNF) (r : Digit p → Nat) (c : Fin (m p) → Nat)
    (positive : ∀ j,0<r j) (nonempty : 0<m p) (contains : ∀ j,widthAt p j≤c j) :
    0<MixedRadix.value (tape r) (tape (anchorDigit p c)) := by
  let first : Fin (m p) := ⟨0,nonempty⟩
  apply positive_digit _ _ (fun j => positive ((digitIndex p).decode j)) ((digitIndex p).encode (.inl first))
  change 0<anchorDigit p c ((digitIndex p).decode ((digitIndex p).encode (.inl first)))
  rw [(digitIndex p).decode_encode]
  change 0<c first+1-widthAt p first
  have := contains first
  omega

private theorem high_intro (t s a : Nat) (before : t<s) (parts : 2*t=s+a) (positive : 0<a) :
    t<s ∧ s<2*t ∧ 2*t-s=a :=
  ⟨before,by omega,by omega⟩

theorem mixed_high (p : CNF) (variables : 0<p.n) (clauses : 0<m p) :
    (output p).target < mass (output p).items ∧
      mass (output p).items < 2*(output p).target ∧
      2*(output p).target-mass (output p).items =
        MixedRadix.value (tape (radix p)) (tape (anchorDigit p (mixCap p))) := by
  have before := last_choice_lt p (radix p) (targetDigit p) (totalDigit p (mixCap p)) variables
    (target_fits p) (fun _ => by change 1<2; decide)
  have parts := anchor_eq p (radix p) (targetDigit p) (mixCap p) (fun _ => rfl) (fun _ => rfl)
    (fun j => cap_bound (widthAt p j)) (fun _ => Nat.two_pow_pos _)
  have positive := anchor_positive p (radix p) (mixCap p)
    (fun j => Nat.zero_lt_of_lt (target_fits p j)) clauses (fun j => cap_bound (widthAt p j))
  rw [mixed_total]
  exact high_intro _ _ _ before parts positive

theorem uniform_high (p : CNF) (variables : 0<p.n) (clauses : 0<m p) :
    (SatSubsetSum.output p).target < mass (SatSubsetSum.output p).items ∧
      mass (SatSubsetSum.output p).items < 2*(SatSubsetSum.output p).target ∧
      2*(SatSubsetSum.output p).target-mass (SatSubsetSum.output p).items =
        MixedRadix.value (fun _ => base (width p)) (tape (anchorDigit p (uniformCap p))) := by
  let r : Digit p → Nat := fun _ => base (width p)
  have covered (j : Fin (m p)) := Nat.le_trans (SatDigitWitnesses.clause_width p j) (cap_bound (width p))
  have before := last_choice_lt p r (SatSubsetSum.targetDigit p) (totalDigit p (uniformCap p)) variables
    (SatSubsetSum.target_digit_fits p) (fun _ => by change 1<2; decide)
  have parts := anchor_eq p r (SatSubsetSum.targetDigit p) (uniformCap p) (fun _ => rfl) (fun _ => rfl)
    covered (fun _ => Nat.two_pow_pos _)
  have positive := anchor_positive p r (uniformCap p) (fun _ => base_positive _) clauses covered
  rw [uniform_total]
  change UnsignedRadix.value _ (tape (SatSubsetSum.targetDigit p))<_ ∧
    _<2*UnsignedRadix.value _ (tape (SatSubsetSum.targetDigit p)) ∧
      2*UnsignedRadix.value _ (tape (SatSubsetSum.targetDigit p)) - _ = _
  rw [← MixedRadix.uniform]
  exact high_intro _ _ _ before parts positive

theorem anchor_le (p : CNF) (variables : 0<p.n) (clauses : 0<m p) :
    2*(output p).target-mass (output p).items ≤
      2*(SatSubsetSum.output p).target-mass (SatSubsetSum.output p).items := by
  rw [(mixed_high p variables clauses).2.2,(uniform_high p variables clauses).2.2]
  apply MixedRadix.monotone _ _ _ _ (fun i => SatMixedSumBounds.radix_le p _)
  intro i
  change anchorDigit p (mixCap p) ((digitIndex p).decode i)≤anchorDigit p (uniformCap p) ((digitIndex p).decode i)
  cases (digitIndex p).decode i with
  | inl j =>
    exact Nat.sub_le_sub_right
      (Nat.add_le_add_right (MixedRadix.cap_mono (SatDigitWitnesses.clause_width p j)) 1) _
  | inr j => exact Nat.le_refl _

theorem mixed_item_positive (p : CNF) (v : Item p) : 0<itemValue p v := by
  have hit : ∃ j : Digit p,0<digits p v j := by
    rcases v with ⟨i,side⟩|⟨j,b⟩
    · refine ⟨.inr i,?_⟩
      cases side <;> simp [digits,choiceWeight]
    · refine ⟨.inl j,?_⟩
      have power := Nat.two_pow_pos b.val
      exact Nat.lt_of_lt_of_le power (by simp [digits,slackWeight])
  obtain ⟨j,positive⟩ := hit
  apply positive_digit _ _ (fun k => Nat.zero_lt_of_lt (target_fits p ((digitIndex p).decode k)))
    ((digitIndex p).encode j)
  simpa [Function.comp_def,(digitIndex p).decode_encode] using positive

theorem uniform_item_positive (p : CNF) (v : SatSubsetSum.Item p) : 0<SatSubsetSum.itemValue p v := by
  have hit : ∃ j : Digit p,0<SatSubsetSum.digits p v j := by
    rcases v with ⟨i,side⟩|⟨j,b⟩
    · refine ⟨.inr i,?_⟩
      cases side <;> simp [SatSubsetSum.digits,SatSubsetSum.choiceWeight]
    · refine ⟨.inl j,?_⟩
      have power := Nat.two_pow_pos b.val
      exact Nat.lt_of_lt_of_le power (by simp [SatSubsetSum.digits,SatSubsetSum.slackWeight])
  obtain ⟨j,positive⟩ := hit
  unfold SatSubsetSum.itemValue
  rw [← MixedRadix.uniform]
  apply positive_digit _ _ (fun _ => base_positive _) ((digitIndex p).encode j)
  simpa [Function.comp_def,(digitIndex p).decode_encode] using positive

theorem high_fields (s : NumericILP.SumInstance) (live : 0<s.n) (weights : ∀ i,0<s.items i)
    (feasible : s.target≤mass s.items) (high : mass s.items<2*s.target) :
    (PartitionPolicy.output s).n=s.n+1 ∧
      (PartitionPolicy.output s).itemBits=
        max (BinaryWidths.width (2*s.target-mass s.items))
          (BinaryWidths.width (UnsignedFields.maximum (SumNormalize.itemData s))) := by
  have absent := PositivePartitionCodec.zero_count s weights
  have tags : ZeroSum.tagMass s=0 := by simp [ZeroSum.tagMass,absent]
  have outside : ¬(s.n=3 ∧ s.target=0 ∧ ∀ i,s.items i=0) :=
    fun h => Nat.ne_of_gt (weights ⟨0,live⟩) (h.2.2 _)
  have nonempty : ¬(s.n=0 ∧ s.target=0) := fun h => Nat.ne_of_gt live h.1
  have low : ¬ 2*s.target<mass s.items := by omega
  have fields := PartitionVectors.parameters s
  simp only [PartitionVectors.vector,ite_eq_right outside,PartitionVectors.baseVector,
    ite_eq_right (Nat.not_lt_of_ge feasible),ite_eq_right nonempty,PartitionVectors.expandedN,
    PartitionVectors.expandedBits,PartitionVectors.expandedMaximum,absent,tags,ite_true,Nat.add_zero,
    Nat.mul_zero,Nat.max_zero,PartitionVectors.shapeN,PartitionVectors.shapeBits,
    ite_eq_right low,ite_eq_left high,UnsignedFields.width_max] at fields
  exact fields

theorem partition_dominance (p : CNF) (variables : 0<p.n) (clauses : 0<m p) :
    let a := PartitionPolicy.output (output p)
    let b := PartitionPolicy.output (SatSubsetSum.output p)
    a.n≤b.n ∧ a.itemBits≤b.itemBits ∧ PartitionForward.payload a≤PartitionForward.payload b := by
  have nMix : 0<(output p).n := by
    change 0<size p
    rw [size_formula]
    omega
  have nUniform : 0<(SatSubsetSum.output p).n := by
    change 0<p.n*2+m p*SatSubsetSum.q p
    omega
  have hm := mixed_high p variables clauses
  have hu := uniform_high p variables clauses
  have a := high_fields (output p) nMix (fun i => mixed_item_positive p ((itemIndex p).decode i))
    (Nat.le_of_lt hm.1) hm.2.1
  have b := high_fields (SatSubsetSum.output p) nUniform
    (fun i => uniform_item_positive p ((SatSubsetSum.itemIndex p).decode i)) (Nat.le_of_lt hu.1) hu.2.1
  dsimp only
  have items : (PartitionPolicy.output (output p)).n≤(PartitionPolicy.output (SatSubsetSum.output p)).n := by
    rw [a.1,b.1]
    exact Nat.add_le_add_right (SatMixedSumBounds.size_le p) _
  have fields : (PartitionPolicy.output (output p)).itemBits≤
      (PartitionPolicy.output (SatSubsetSum.output p)).itemBits := by
    rw [a.2,b.2]
    have compared := (SatMixedSumBounds.fields_le p).1
    have am : (output p).itemBits=BinaryWidths.width (UnsignedFields.maximum (SumNormalize.itemData (output p))) :=
      (SumFields.parameters _ _).2.2.2.1
    have bm : (SatSubsetSum.output p).itemBits=
        BinaryWidths.width (UnsignedFields.maximum (SumNormalize.itemData (SatSubsetSum.output p))) :=
      (SumFields.parameters _ _).2.2.2.1
    rw [am,bm] at compared
    exact Nat.max_le.mpr ⟨Nat.le_trans (UnsignedFields.width_mono _ _ (anchor_le p variables clauses))
      (Nat.le_max_left _ _),Nat.le_trans compared (Nat.le_max_right _ _)⟩
  exact ⟨items,fields,Nat.mul_le_mul items fields⟩

end NPFormal.SatMixedPartition
