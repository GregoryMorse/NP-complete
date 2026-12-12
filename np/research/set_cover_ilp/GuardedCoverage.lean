import ResolvedCoverage
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GuardedCoverage
open BinaryILP

def rejects (p : SetInstance) : Prop :=
  p.bound < 0 ∨ (∃ e, ∀ i, p.incidence e i=false) ∨ (p.bound=0 ∧ 0<p.elements)

instance (p : SetInstance) : Decidable (rejects p) := by
  unfold rejects
  infer_instance

theorem zero_only (p : SetInstance) (zero : p.bound=0) (w : Fin p.rows → Bool)
    (valid : Covers p w) : w=(fun _ => false) := by
  have bounded := valid.1
  rw [zero,SetCoverILP.chosen_card] at bounded
  have none : VertexSubsets.card w=0 := by omega
  funext i
  exact FiniteRegions.zero_at _ w none i (List.mem_finRange i)

theorem rejects_empty (p : SetInstance) (dead : rejects p)
    (w : Fin p.rows → Bool) : ¬Covers p w := by
  rcases dead with negative | missing | ⟨zero,obligation⟩
  · exact ResolvedCoverage.obvious_empty p (.inl negative) w
  · exact ResolvedCoverage.obvious_empty p (.inr missing) w
  · intro valid
    obtain ⟨i,selected,_⟩ := valid.2 ⟨0,obligation⟩
    rw [zero_only p zero w valid] at selected
    exact Bool.noConfusion selected

theorem zero_has_no_obligations (p : SetInstance) (zero : p.bound=0)
    (live : ¬rejects p) : p.elements=0 :=
  Nat.eq_zero_of_not_pos fun positive => live (.inr (.inr ⟨zero,positive⟩))

def singletonWitnesses (p : SetInstance) (zero : p.bound=0) (none : p.elements=0) :
    WitnessEquiv (Solutions coverProblem p) (Solutions BinaryILP.problem trueInstance) where
  encode _ := ⟨emptyWord,true_accepts emptyWord⟩
  decode _ := ⟨fun _ => false, by
    constructor
    · rw [zero,SetCoverILP.chosen_card]
      simp [VertexSubsets.card,FiniteRegions.card]
    · intro e
      exact (Nat.not_lt_zero e.val (none ▸ e.isLt)).elim⟩
  decode_encode w := Subtype.ext (zero_only p zero w.val w.property).symm
  encode_decode w := (true_unique w).symm

def output (p : SetInstance) : BinaryILP.Instance :=
  if rejects p then falseInstance
  else if p.bound=0 then trueInstance
  else if (p.rows : Int) ≤ p.bound then ResolvedCoverage.output p
  else SetCoverILP.output (MinimalCoverage.output p)

def witnesses (p : SetInstance) :
    WitnessEquiv (Solutions coverProblem p) (Solutions BinaryILP.problem (output p)) := by
  unfold output
  split
  · next dead => exact ResolvedCoverage.emptyWitnesses p (rejects_empty p dead)
  · next live =>
    split
    · next zero => exact singletonWitnesses p zero (zero_has_no_obligations p zero live)
    · by_cases large : (p.rows : Int) ≤ p.bound
      · rw [ite_eq_left large]
        exact ResolvedCoverage.reduction.witnesses ⟨p,large⟩
      · rw [ite_eq_right large]
        exact MinimalCoverage.coverILP.witnesses p

def coverILP : ParsimoniousReduction coverProblem BinaryILP.problem := ⟨output,witnesses⟩
def hittingILP : ParsimoniousReduction hittingProblem BinaryILP.problem :=
  hittingToCover.trans coverILP

def dimensions (p : BinaryILP.Instance) : Nat × Nat × Nat × Nat × Nat × Nat :=
  (p.n,p.rows.length,nonzeros p,p.coefficientBits,p.rhsBits,payload p)

private theorem dimensions_eq (p : BinaryILP.Instance) (n m z a b d : Nat)
    (fields : p.n=n ∧ p.rows.length=m ∧ nonzeros p=z ∧
      p.coefficientBits=a ∧ p.rhsBits=b ∧ payload p=d) : dimensions p=(n,m,z,a,b,d) := by
  rcases fields with ⟨hn,hm,hz,ha,hb,hd⟩
  simp only [dimensions,hn,hm,hz,ha,hb,hd]

theorem parameters (p : SetInstance) :
    let f := MinimalCoverage.output p
    let q := f.elements
    let j := IndexedExactCover.incidences (SetCoverILP.matrix f)
    let b := SignedWidths.width p.bound
    dimensions (output p) =
      if rejects p then (0,1,0,1,1,1)
      else if p.bound=0 then (0,0,0,1,1,0)
      else if (p.rows : Int) ≤ p.bound then (p.rows,q,j,1,1,(p.rows+1)*q)
      else (p.rows,q+1,j+p.rows,2,b,(2*p.rows+b)*(q+1)) := by
  simp only [output]
  split
  · exact dimensions_eq falseInstance _ _ _ _ _ _ false_parameters
  · next live =>
    split
    · exact dimensions_eq trueInstance _ _ _ _ _ _ true_parameters
    · next nonzero =>
      by_cases large : (p.rows : Int) ≤ p.bound
      · simp only [ite_eq_left large]
        exact dimensions_eq _ _ _ _ _ _ _ (ResolvedCoverage.parameters p)
      · simp only [ite_eq_right large]
        have nonempty : p.rows≠0 := by
          intro empty
          have nonnegative : ¬p.bound<0 := fun h => live (.inl h)
          simp only [empty,Int.natCast_zero] at large
          omega
        let f := MinimalCoverage.output p
        change dimensions (SetCoverILP.output f) = _
        have coefficient : (SetCoverILP.output f).coefficientBits=2 := by
          rw [SetCoverILP.coefficient_width]
          simp [show f.rows≠0 from nonempty]
        apply dimensions_eq
        refine ⟨rfl,SetCoverILP.row_count f,SetCoverILP.nonzero_count f,coefficient,
          SetCoverILP.rhs_width f,?_⟩
        rw [BinaryILP.payload,SetCoverILP.row_count,coefficient,SetCoverILP.rhs_width]
        change (p.rows*(f.elements+1))*2+(f.elements+1)*SignedWidths.width p.bound = _
        rw [Nat.add_mul (2*p.rows) (SignedWidths.width p.bound)]
        ac_rfl

/-- Every resolved constant branch has a componentwise minimal dense format. -/
theorem constant_minimum (p : SetInstance) (known : rejects p ∨ p.bound=0)
    (other : BinaryILP.Instance)
    (correct : (∃ w, Covers p w) ↔ ∃ w, accepts other w) : ILPCosts.Below (output p) other := by
  by_cases dead : rejects p
  · rw [output,ite_eq_left dead]
    apply ILPCosts.false_minimum
    intro w accepted
    obtain ⟨s,valid⟩ := correct.mpr ⟨w,accepted⟩
    exact rejects_empty p dead s valid
  · rw [output,ite_eq_right dead,ite_eq_left (known.resolve_left dead)]
    exact ILPCosts.true_minimum other

theorem dominates_fixed (p : SetInstance) :
    ILPCosts.Below (output p) (SetCoverILP.output (MinimalCoverage.output p)) := by
  by_cases known : rejects p ∨ p.bound=0
  · apply constant_minimum p known
    constructor
    · rintro ⟨w,ok⟩
      let image := (MinimalCoverage.coverILP.witnesses p).encode ⟨w,ok⟩
      exact ⟨image.val,image.property⟩
    · rintro ⟨w,ok⟩
      let preimage := (MinimalCoverage.coverILP.witnesses p).decode ⟨w,ok⟩
      exact ⟨preimage.val,preimage.property⟩
  · unfold output
    rw [ite_eq_right (fun h => known (.inl h)),ite_eq_right (fun h => known (.inr h))]
    by_cases large : (p.rows : Int) ≤ p.bound
    · rw [ite_eq_left large]
      apply ILPCosts.pack_sublist
      exact List.sublist_append_left _ _
    · rw [ite_eq_right large]
      exact ILPCosts.refl _

end NPFormal.GuardedCoverage
