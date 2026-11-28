import NPFormal.Numeric.SatSubsetSum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatSubsetSum
open SatDigitWitnesses PositionalDigits

theorem choice_index (p : CNF) (i : Fin p.n) (sign : Bool) :
    ((itemIndex p).encode (.inl (i,sign))).val=2*i.val+(if sign then 1 else 0) := by
  change i.val*2+(if sign then 1 else 0)=_
  rw [Nat.mul_comm]

private theorem product_index (n k : Nat) (x : Fin n × Fin k) :
    ((products n k).encode x).val=x.1.val*k+x.2.val := by
  cases k with
  | zero => exact Fin.elim0 x.2
  | succ k => rfl

theorem slack_index (p : CNF) (j : Fin (m p)) (b : Fin (q p)) :
    ((itemIndex p).encode (.inr (j,b))).val=p.n*2 + j.val*q p+b.val := by
  change p.n*2+((products (m p) (q p)).encode (j,b)).val=_
  rw [product_index]
  exact (Nat.add_assoc _ _ _).symm

theorem clause_position (p : CNF) (j : Fin (m p)) :
    ((digitIndex p).encode (.inl j)).val=j.val := rfl

theorem choice_position (p : CNF) (i : Fin p.n) :
    ((digitIndex p).encode (.inr i)).val=m p+i.val := rfl

theorem parameters (p : CNF) :
    (output p).n=p.n*2+m p*q p ∧ (output p).target=target p ∧
    (output p).itemBits=BinaryWidths.width (UnsignedFields.maximum
      ((List.finRange (size p)).map (itemValue p ∘ (itemIndex p).decode))) ∧
    (output p).targetBits=BinaryWidths.width (target p) ∧
    SumFields.payload (output p)=(p.n*2+m p*q p)*(output p).itemBits+(output p).targetBits := by
  refine ⟨rfl,rfl,(SumFields.parameters _ _).2.2.2.1,rfl,rfl⟩

theorem coefficient_fits (p : CNF) (item : Item p) (j : Digit p) :
    digits p item j < base (SatDigitWitnesses.width p) := by
  cases j with
  | inl j =>
    have count : occurrence p j item ≤ SatDigitWitnesses.width p :=
      Nat.le_trans List.countP_le_length (clause_width p j)
    have slack : slackWeight p j item < cap (SatDigitWitnesses.width p) := by
      cases item with
      | inl i => exact Nat.two_pow_pos _
      | inr pair =>
        obtain ⟨i,bit⟩ := pair
        change (if i=j then 2^bit.val else 0) < 2^q p
        by_cases same : i=j
        · rw [ite_eq_left same]
          exact Nat.pow_lt_pow_right (by decide : 1<2) bit.isLt
        · rw [ite_eq_right same]
          exact Nat.two_pow_pos _
    exact Nat.lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt count slack) (Nat.le_max_right _ _)
  | inr i =>
    change choiceWeight p i item < base _
    have three := Nat.le_max_left 3 (SatDigitWitnesses.width p+cap (SatDigitWitnesses.width p))
    unfold choiceWeight base
    split <;> split <;> omega

theorem base_bound (k : Nat) : base k≤2^(slackBits k+2) := by
  have covered := cap_bound k
  have positive := Nat.two_pow_pos (slackBits k)
  unfold base cap at *
  rw [Nat.pow_add]
  change max 3 (k+2^slackBits k) ≤ 2^slackBits k*4
  exact Nat.max_le.mpr ⟨by omega,by omega⟩

def bitBudget (p : CNF) : Nat := max 1 ((q p+2)*(m p+p.n))

theorem radix_capacity (p : CNF) :
    base (SatDigitWitnesses.width p)^(m p+p.n) ≤ 2^bitBudget p := by
  have bound := Nat.pow_le_pow_left (base_bound (SatDigitWitnesses.width p)) (m p+p.n)
  rw [← Nat.pow_mul] at bound
  exact Nat.le_trans bound (Nat.pow_le_pow_right (by decide) (Nat.le_max_right _ _))

theorem field_bounds (p : CNF) :
    (output p).itemBits≤bitBudget p ∧ (output p).targetBits≤bitBudget p := by
  have positive : 0<bitBudget p := Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)
  apply SumFields.fields_minimum _ _ _ _ positive positive
  · intro i
    exact Nat.lt_of_lt_of_le (UnsignedRadix.capacity _ _ (fun j =>
      coefficient_fits p ((itemIndex p).decode i) ((digitIndex p).decode j))) (radix_capacity p)
  · exact Nat.lt_of_lt_of_le (UnsignedRadix.capacity _ _ (fun j =>
      target_digit_fits p ((digitIndex p).decode j))) (radix_capacity p)

theorem payload_bound (p : CNF) : SumFields.payload (output p) ≤ (size p+1)*bitBudget p := by
  have bounds := field_bounds p
  rw [Nat.add_mul,Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ bounds.1) bounds.2

theorem polynomial_payload (p : CNF) :
    SumFields.payload (output p) ≤
      (p.n*2+m p*SatDigitWitnesses.width p+1) *
        max 1 ((SatDigitWitnesses.width p+2)*(m p+p.n)) := by
  let k := SatDigitWitnesses.width p
  have enough : k≤2^k := Nat.le_trans (Nat.le_succ _) (PartitionSum.cardinal_power _)
  have qBound : q p≤k := slackBits_minimum k k enough
  apply Nat.le_trans (payload_bound p)
  apply Nat.mul_le_mul
  · have slack := Nat.mul_le_mul_left (m p) qBound
    change p.n*2+m p*q p+1 ≤ p.n*2+m p*k+1
    omega
  · apply Nat.max_le.mpr
    refine ⟨Nat.le_max_left _ _, Nat.le_trans ?_ (Nat.le_max_right _ _)⟩
    apply Nat.mul_le_mul_right
    omega

def satTruth (p : CNF) (a : Fin p.n → Bool) : Bool :=
  p.clauses.all (fun row => row.any (fun l => l.eval a))

theorem count_eq (p : CNF) :
    CountCubes.count (NumericILP.sumTruth (output p)) = CountCubes.count (satTruth p) := by
  let source := (WitnessEquiv.refl (Fin p.n → Bool)).restrict
    (fun w => satTruth p w=true) (fun w => p.Satisfied w)
    (fun w => (PalomarBridge.satisfied_iff_all p w).symm)
  have counted := PartitionCore.count_of_equiv (NumericILP.sumTruth (output p))
    (source.trans (witnesses p)) (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (satTruth p))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (satTruth p))

end NPFormal.SatSubsetSum
