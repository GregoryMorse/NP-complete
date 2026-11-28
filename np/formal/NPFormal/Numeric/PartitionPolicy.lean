import NPFormal.Numeric.ForwardCosts
import NPFormal.Numeric.FreeThreePartition
import NPFormal.Numeric.PartitionOrientation
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionPolicy
open PartitionCore NumericILP ReductionChoice

/-- Declared padding does not remove any of the three indexed free choices. -/
def freeModels (p : SumInstance) (dimension : p.n=3) (zero : p.target=0)
    (items : ∀ i,p.items i=0) : WitnessEquiv (Solutions sumProblem p) (Fin 3 → Bool) := by
  rcases p with ⟨n,a,t,bA,bT,bAPositive,bTPositive,aFit,tFit⟩
  change n=3 at dimension
  subst n
  refine ⟨fun w => w.val,fun w => ⟨w,?_⟩,fun _ => Subtype.ext rfl,fun _ => rfl⟩
  apply decide_eq_true
  change weight a w=t
  change t=0 at zero
  have same : a=(fun _ : Fin 3 => 0) := funext items
  rw [same,zero]
  simp [weight,LinearPairs.naturalValue,List.finRange_succ]

def freeCandidate (p : SumInstance) (dimension : p.n=3) (zero : p.target=0)
    (items : ∀ i,p.items i=0) : Candidate sumProblem PartitionSum.problem p :=
  ⟨FreeThreePartition.output,((freeModels p dimension zero items).trans FreeThree.sourceFree).trans
    FreeThreePartition.witnesses⟩

/-- Keep the general proof-carrying portfolio and add the smaller fixed case. -/
def candidate (p : SumInstance) : Candidate sumProblem PartitionSum.problem p :=
  if dimension : p.n=3 then
    if zero : p.target=0 ∧ ∀ i,p.items i=0 then freeCandidate p dimension zero.1 zero.2
    else PartitionForward.candidate p
  else PartitionForward.candidate p

def output (p : SumInstance) : PartitionSum.Instance := (candidate p).destination

def witnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions PartitionSum.problem (output p)) :=
  (candidate p).witnesses

def reduction : ParsimoniousReduction sumProblem PartitionSum.problem :=
  ReductionChoice.reduction candidate

theorem count_eq (p : SumInstance) :
    CountCubes.count (truth (output p).items)=CountCubes.count (sumTruth p) := by
  have counted := PartitionCore.count_of_equiv (truth (output p).items) (witnesses p)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (sumTruth p))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (sumTruth p))

theorem free_output (p : SumInstance) (dimension : p.n=3) (zero : p.target=0)
    (items : ∀ i,p.items i=0) : output p=FreeThreePartition.output := by
  simp only [output,candidate,dite_eq_left dimension,dite_eq_left (And.intro zero items),freeCandidate]

theorem free_parameters (p : SumInstance) (dimension : p.n=3) (zero : p.target=0)
    (items : ∀ i,p.items i=0) :
    (output p).n=7 ∧ (output p).itemBits=2 ∧ PartitionForward.payload (output p)=14 := by
  rw [free_output p dimension zero items]
  exact FreeThreePartition.parameters

theorem fallback (p : SumInstance) (outside : ¬(p.n=3 ∧ p.target=0 ∧ ∀ i,p.items i=0)) :
    output p=PartitionForward.output p := by
  unfold output candidate
  split
  · rename_i dimension
    have notZero : ¬(p.target=0 ∧ ∀ i,p.items i=0) := fun h => outside ⟨dimension,h⟩
    simp only [dite_eq_right notZero,PartitionForward.output]
    rfl
  · rfl

theorem expanded_maximum (p : SumInstance) :
    UnsignedFields.maximum (SumNormalize.itemData (ZeroSum.output p))=
      max (UnsignedFields.maximum (SumNormalize.itemData p))
        (if ZeroSum.zeroCount p=0 then 0 else ZeroSum.base p*2^(ZeroSum.zeroCount p-1)) := by
  change UnsignedFields.maximum ((List.finRange _).map
    (ZeroLayout.expanded (ZeroSum.description p).pattern _))=_
  rw [ZeroStats.maximum_expanded,ZeroStats.tag_largest_formula,ZeroSum.base_formula]
  have sourceMaximum := ZeroStats.maximum_source (ZeroSum.description p).pattern
  rw [(ZeroSum.description p).original] at sourceMaximum
  rw [← sourceMaximum]
  rfl

theorem base_free_payload (p : SumInstance) (dimension : p.n=3) (zero : p.target=0)
    (items : ∀ i,p.items i=0) : PartitionForward.payload (PartitionForward.output p)=32 := by
  have data : SumNormalize.itemData p=[0,0,0] := by
    rcases p with ⟨n,a,t,bA,bT,bAPositive,bTPositive,aFit,tFit⟩
    change n=3 at dimension
    subst n
    change (List.finRange 3).map a=[0,0,0]
    have same : a=(fun _ : Fin 3 => 0) := funext items
    rw [same]
    decide
  have sourceMass : mass p.items=0 := by
    change (SumNormalize.itemData p).sum=0
    rw [data]
    rfl
  have zeros : ZeroSum.zeroCount p=3 := by rw [ZeroSum.zero_count,data];decide
  have base : ZeroSum.base p=1 := by
    simp only [ZeroSum.base,ZeroSum.radius,zero,sourceMass]
    rfl
  have shift : ZeroSum.tagMass p=7 := by
    simp only [ZeroSum.tagMass,base,zeros]
  let q := ZeroSum.output p
  have count : q.n=6 := by simpa only [dimension,zeros] using (ZeroSum.parameters p).1
  have goal : q.target=7 := by simpa only [zero,shift,Nat.zero_add] using (ZeroSum.parameters p).2.1
  have total : mass q.items=14 := by simpa only [sourceMass,shift,Nat.zero_add] using ZeroSum.mass_formula p
  have largest : UnsignedFields.maximum (SumNormalize.itemData q)=4 := by
    rw [expanded_maximum,data,zeros,base]
    rfl
  have feasible : q.target≤mass q.items := by omega
  have low : ¬2*q.target<mass q.items := by omega
  have high : ¬mass q.items<2*q.target := by omega
  have referenceCost : PartitionForward.payload (AnchorPartition.output q (ZeroSum.positive_items p))=32 := by
    simp only [PartitionForward.payload,(AnchorPartition.parameters q (ZeroSum.positive_items p)).1,
      (AnchorPartition.parameters q (ZeroSum.positive_items p)).2,ite_eq_left feasible,
      count,goal,total,largest]
    simp [BinaryWidths.width,ORRecurrence.digits]
  have parityCost : PartitionForward.payload (BalancedMarkers.output q (ZeroSum.positive_items p) 2 (by decide))=32 := by
    simp only [PartitionForward.payload,(BalancedMarkers.parameters q (ZeroSum.positive_items p) 2 (by decide)).1,
      (BalancedMarkers.parameters q (ZeroSum.positive_items p) 2 (by decide)).2.2,count,largest]
    simp [BinaryWidths.width,ORRecurrence.digits]
  have large : ¬mass p.items<p.target := by omega
  have nonempty : ¬(p.n=0 ∧ p.target=0) := by omega
  change PartitionForward.payload (PartitionForward.candidate p).destination=32
  simp only [PartitionForward.candidate,dite_eq_right large,dite_eq_right nonempty]
  change PartitionForward.payload (PartitionForward.positive q (ZeroSum.positive_items p)).destination=32
  simp only [PartitionForward.positive,dite_eq_right low,dite_eq_right high]
  rw [ReductionChoice.prefer_min (P:=sumProblem) (Q:=PartitionSum.problem) (input:=q)
    PartitionForward.payload _ _,referenceCost,parityCost]
  rfl

theorem payload_dominance (p : SumInstance) :
    PartitionForward.payload (output p)≤PartitionForward.payload (PartitionForward.output p) := by
  by_cases dimension : p.n=3
  · by_cases zero : p.target=0 ∧ ∀ i,p.items i=0
    · rw [free_output p dimension zero.1 zero.2,base_free_payload p dimension zero.1 zero.2]
      exact Nat.le_of_lt (show PartitionForward.payload FreeThreePartition.output<32 from by
        change FreeThreePartition.output.n*FreeThreePartition.output.itemBits<32
        rw [FreeThreePartition.parameters.2.2]
        decide)
    · rw [fallback p (fun h => zero h.2)]
      exact Nat.le_refl _
  · rw [fallback p (fun h => dimension h.1)]
    exact Nat.le_refl _

theorem free_payload_strict (p : SumInstance) (dimension : p.n=3) (zero : p.target=0)
    (items : ∀ i,p.items i=0) :
    PartitionForward.payload (output p)<PartitionForward.payload (PartitionForward.output p) := by
  rw [(free_parameters p dimension zero items).2.2,base_free_payload p dimension zero items]
  decide

theorem polynomial_payload (p : SumInstance) :
    PartitionForward.payload (output p)≤ForwardCosts.budget p :=
  Nat.le_trans (payload_dominance p) (ForwardCosts.polynomial_payload p)

theorem raw_recovery (p : SumInstance) :
    CountCubes.count (raw (output p).items)=CountCubes.count (sumTruth p)*
      PartitionOrientation.factor (output p).n := by
  rw [← count_eq p]
  generalize output p=q
  rcases q with ⟨n,a,b,bPositive,fit,aPositive⟩
  cases n with
  | zero =>
    simp only [PartitionOrientation.factor,ite_true,Nat.mul_one]
    exact (PartitionCore.empty_counts a).1.trans (PartitionCore.empty_counts a).2.symm
  | succ n => simpa only [PartitionOrientation.factor,Nat.succ_ne_zero,ite_false] using raw_count a

theorem raw_division (p : SumInstance) :
    CountCubes.count (raw (output p).items)/PartitionOrientation.factor (output p).n=
      CountCubes.count (sumTruth p) := by
  rw [raw_recovery]
  exact Nat.mul_div_cancel _ (PartitionOrientation.factor_positive _)

def rawReduction : UniformReduction sumProblem PartitionOrientation.problem where
  map := output
  factor p := PartitionOrientation.factor (output p).n
  positive p := PartitionOrientation.factor_positive (output p).n
  witnesses p := (PartitionOrientation.witnesses (output p).items).symm.trans
    ((witnesses p).symm.product (WitnessEquiv.refl _))

end NPFormal.PartitionPolicy
