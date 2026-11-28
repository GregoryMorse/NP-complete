import NPFormal.Numeric.ZeroBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ZeroDominance
open PartitionCore NumericILP ZeroLayout

theorem no_extra_at {n m : Nat} (p : Pattern n m) (target b : Nat)
    (admissible : ZeroSound.radius p target<b) (w : Fin m → Bool)
    (accepted : weight (expanded p b) w=target+ZeroLayout.tagMass p b) :
    weight (source p) (decode p w)=target ∧ ∀ term∈terms p b w,term.2=0 := by
  have identity := ZeroWeights.decomposition p b w
  rw [accepted] at identity
  simp only [Int.natCast_add] at identity
  have bounded := ZeroSound.residual_bound p target (decode p w)
  have loose : -((b-1 : Nat) : Int)≤(weight (source p) (decode p w) : Int)-(target : Int) ∧
      (weight (source p) (decode p w) : Int)-(target : Int)≤((b-1 : Nat) : Int) := by omega
  have separated : PartitionTags.Separates (b-1) ((terms p b w).map Prod.fst) := by
    rw [term_weights]
    exact PartitionTags.binary_separates b (zeros p) (by omega)
  have result := PartitionTags.no_cancellation (b-1) (terms p b w)
    ((weight (source p) (decode p w) : Int)-(target : Int)) separated (terms_range p b w)
    loose (by omega)
  exact ⟨by omega,result.2⟩

def witnessesAt {n m : Nat} (p : Pattern n m) (target b : Nat)
    (admissible : ZeroSound.radius p target<b) :
    WitnessEquiv {w : Fin n → Bool // weight (source p) w=target}
      {w : Fin m → Bool // weight (expanded p b) w=target+ZeroLayout.tagMass p b} where
  encode w := ⟨encode p w.val,by rw [ZeroWeights.encode_weight,w.property]⟩
  decode w := ⟨decode p w.val,(no_extra_at p target b admissible w.val w.property).1⟩
  decode_encode w := Subtype.ext (ZeroLayout.decode_encode p w.val)
  encode_decode w := Subtype.ext (reconstruct p b w.val (no_extra_at p target b admissible w.val w.property).2)

def outputAt (p : SumInstance) (b : Nat) : SumInstance :=
  SumFields.pack (expanded (ZeroSum.description p).pattern b)
    (p.target+ZeroLayout.tagMass (ZeroSum.description p).pattern b)

def ordinaryAt (p : SumInstance) (b : Nat) (admissible : ZeroSum.radius p<b) :
    WitnessEquiv (Solutions sumProblem p) (Solutions sumProblem (outputAt p b)) :=
  ((ZeroSum.original p).trans (witnessesAt (ZeroSum.description p).pattern p.target b (by
    simpa only [ZeroSound.radius,ZeroSum.radius,(ZeroSum.description p).original] using admissible))).trans
    (SumFields.witnesses _ _)

theorem admissible_minimum (p : SumInstance) (b : Nat) (admissible : ZeroSum.radius p<b) :
    ZeroSum.base p≤b := by unfold ZeroSum.base;omega

theorem values_mono (p : SumInstance) (b c : Nat) (order : b≤c) :
    ∀ i,(outputAt p b).items i≤(outputAt p c).items i :=
  expanded_mono (ZeroSum.description p).pattern b c order

theorem target_mono (p : SumInstance) (b c : Nat) (order : b≤c) :
    (outputAt p b).target≤(outputAt p c).target :=
  Nat.add_le_add_left (tag_mass_mono (ZeroSum.description p).pattern b c order) p.target

theorem fields_mono (p : SumInstance) (b c : Nat) (order : b≤c) :
    (outputAt p b).itemBits≤(outputAt p c).itemBits ∧
      (outputAt p b).targetBits≤(outputAt p c).targetBits :=
  SumFields.fields_minimum _ _ _ _ (outputAt p c).itemBitsPositive (outputAt p c).targetBitsPositive
    (fun i => Nat.lt_of_le_of_lt (values_mono p b c order i) ((outputAt p c).itemsFit i))
    (Nat.lt_of_le_of_lt (target_mono p b c order) (outputAt p c).targetFits)

theorem payload_mono (p : SumInstance) (b c : Nat) (order : b≤c) :
    SumFields.payload (outputAt p b)≤SumFields.payload (outputAt p c) :=
  Nat.add_le_add (Nat.mul_le_mul_left _ (fields_mono p b c order).1) (fields_mono p b c order).2

theorem default_eq (p : SumInstance) : ZeroSum.output p=outputAt p (ZeroSum.base p) := by
  simp only [ZeroSum.output,outputAt,ZeroSound.goal,ZeroSum.base_formula]

theorem fields_optimum (p : SumInstance) (b : Nat) (admissible : ZeroSum.radius p<b) :
    (ZeroSum.output p).itemBits≤(outputAt p b).itemBits ∧
      (ZeroSum.output p).targetBits≤(outputAt p b).targetBits := by
  rw [default_eq]
  exact fields_mono p _ b (admissible_minimum p b admissible)

theorem payload_optimum (p : SumInstance) (b : Nat) (admissible : ZeroSum.radius p<b) :
    SumFields.payload (ZeroSum.output p)≤SumFields.payload (outputAt p b) := by
  rw [default_eq]
  exact payload_mono p _ b (admissible_minimum p b admissible)

theorem reference_admissible (p : SumInstance) (feasible : p.target≤mass p.items) :
    ZeroSum.radius p<mass p.items+1 := by unfold ZeroSum.radius;omega

def referenceWitnesses (p : SumInstance) (feasible : p.target≤mass p.items) :
    WitnessEquiv (Solutions sumProblem p) (Solutions sumProblem (outputAt p (mass p.items+1))) :=
  ordinaryAt p _ (reference_admissible p feasible)

theorem reference_dominance (p : SumInstance) (feasible : p.target≤mass p.items) :
    (ZeroSum.output p).itemBits≤(outputAt p (mass p.items+1)).itemBits ∧
    (ZeroSum.output p).targetBits≤(outputAt p (mass p.items+1)).targetBits ∧
    SumFields.payload (ZeroSum.output p)≤SumFields.payload (outputAt p (mass p.items+1)) :=
  ⟨(fields_optimum p _ (reference_admissible p feasible)).1,
    (fields_optimum p _ (reference_admissible p feasible)).2,
    payload_optimum p _ (reference_admissible p feasible)⟩

end NPFormal.ZeroDominance
