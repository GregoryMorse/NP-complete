import NPFormal.SumNormalize
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SumResolve
open NumericILP

def mass (p : SumInstance) : Nat := (SumNormalize.itemData p).sum

def falseInstance : SumInstance := ⟨0,Fin.elim0,1,1,1,by decide,by decide,fun i => Fin.elim0 i,by decide⟩

theorem value_bound (p : SumInstance) (w : Fin p.n → Bool) :
    LinearPairs.naturalValue (List.finRange p.n) p.items w≤mass p := by
  have general (xs : List (Fin p.n)) : LinearPairs.naturalValue xs p.items w≤(xs.map p.items).sum := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons i rest ih =>
      cases value : w i <;> simp [LinearPairs.naturalValue,value] at ih ⊢ <;> omega
  exact general (List.finRange p.n)

theorem oversized_rejects (p : SumInstance) (large : mass p<p.target)
    (w : Fin p.n → Bool) : sumTruth p w≠true := by
  intro good
  have equal := of_decide_eq_true good
  change LinearPairs.naturalValue (List.finRange p.n) p.items w=p.target at equal
  have bound := value_bound p w
  omega

theorem false_rejects (w : Fin 0 → Bool) : sumTruth falseInstance w≠true := by
  simp [sumTruth,falseInstance,LinearPairs.naturalValue]

def output (p : SumInstance) : SumInstance :=
  if mass p<p.target then falseInstance else SumNormalize.output p

theorem output_large (p : SumInstance) (large : mass p<p.target) : output p=falseInstance :=
  ite_eq_left large

theorem output_small (p : SumInstance) (small : ¬mass p<p.target) : output p=SumNormalize.output p :=
  ite_eq_right small

def witnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions sumProblem (output p)) := by
  change WitnessEquiv {w : Fin p.n → Bool // sumTruth p w=true}
    {w : Fin (output p).n → Bool // sumTruth (output p) w=true}
  unfold output
  by_cases large : mass p<p.target
  · rw [ite_eq_left large]
    exact FiniteResolution.empty (fun w => oversized_rejects p large w.val w.property)
      (fun w => false_rejects w.val w.property)
  · rw [ite_eq_right large]
    exact SumNormalize.witnesses p

def reduction : ParsimoniousReduction sumProblem sumProblem where
  map := output
  witnesses := witnesses

theorem count_eq (p : SumInstance) : CountCubes.count (sumTruth (output p))=CountCubes.count (sumTruth p) := by
  by_cases large : mass p<p.target
  · have sourceZero : sumTruth p=(fun _ => false) := by
      funext w
      cases value : sumTruth p w
      · rfl
      · exact False.elim (oversized_rejects p large w value)
    rw [output_large p large,sourceZero]
    have targetZero : sumTruth falseInstance=(fun _ => false) := by
      funext w
      simp [sumTruth,falseInstance,LinearPairs.naturalValue]
    rw [targetZero]
    rw [CountCubes.count_false,CountCubes.count_false]
  · rw [output_small p large]
    exact SumNormalize.count_eq p

theorem dominance (p : SumInstance) : (output p).n≤p.n ∧
    (output p).itemBits≤p.itemBits ∧ (output p).targetBits≤p.targetBits ∧
    SumNormalize.payload (output p)≤SumNormalize.payload p := by
  by_cases large : mass p<p.target
  · have first := p.itemBitsPositive
    have second := p.targetBitsPositive
    have payload := SumNormalize.minimum_payload p
    simp only [output,ite_eq_left large,falseInstance,SumNormalize.payload] at *
    exact ⟨Nat.zero_le _,by omega,by omega,by simpa using payload⟩
  · simpa only [output,ite_eq_right large,SumNormalize.output] using
      (show p.n≤p.n ∧ (SumNormalize.output p).itemBits≤p.itemBits ∧
        (SumNormalize.output p).targetBits≤p.targetBits ∧
        SumNormalize.payload (SumNormalize.output p)≤SumNormalize.payload p from
        ⟨Nat.le_refl _,(SumNormalize.field_dominance p).1,(SumNormalize.field_dominance p).2,
          SumNormalize.payload_dominance p⟩)

theorem resolved_optimum (p q : SumInstance) (large : mass p<p.target) :
    (output p).n≤q.n ∧ (output p).itemBits≤q.itemBits ∧ (output p).targetBits≤q.targetBits ∧
    SumNormalize.payload (output p)≤SumNormalize.payload q := by
  have first := q.itemBitsPositive
  have second := q.targetBitsPositive
  have payload := SumNormalize.minimum_payload q
  simp only [output,ite_eq_left large,falseInstance,SumNormalize.payload] at *
  exact ⟨Nat.zero_le _,by omega,by omega,by simpa using payload⟩

theorem packed_fields (p : SumInstance) :
    (output p).itemBits=UnsignedFields.field (SumNormalize.itemData (output p)) ∧
    (output p).targetBits=BinaryWidths.width (output p).target := by
  by_cases large : mass p<p.target
  · rw [output_large p large]
    simp [falseInstance,SumNormalize.itemData,UnsignedFields.field,BinaryWidths.one]
  · rw [output_small p large]
    exact ⟨rfl,rfl⟩

theorem false_fixed : output falseInstance=falseInstance := rfl

theorem idempotent (p : SumInstance) : output (output p)=output p := by
  by_cases large : mass p<p.target
  · rw [output_large p large,false_fixed]
  · have normalizedMass : mass (SumNormalize.output p)=mass p := rfl
    have normalizedTarget : (SumNormalize.output p).target=p.target := by
      change SumNormalize.newTarget p=p.target
      by_cases empty : p.n=0
      · have zeroMass : mass p=0 := by
          rcases p with ⟨n,items,target,bA,bT,hA,hT,fitA,fitT⟩
          change n=0 at empty
          subst n
          rfl
        have targetZero : p.target=0 := by omega
        simp [SumNormalize.newTarget,targetZero]
      · simp [SumNormalize.newTarget,empty]
    rw [output_small p large]
    rw [output_small (SumNormalize.output p) (by rw [normalizedMass,normalizedTarget];exact large)]
    exact SumNormalize.idempotent p

end NPFormal.SumResolve
