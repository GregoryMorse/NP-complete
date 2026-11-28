import NPFormal.PartitionSum
import NPFormal.SumResolve
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionPacked
open PartitionSum

def output (p : Instance) : NumericILP.SumInstance := SumResolve.output (PartitionSum.output p)

def witnesses (p : Instance) :
    WitnessEquiv (Solutions problem p) (Solutions NumericILP.sumProblem (output p)) :=
  (PartitionSum.witnesses p).trans (SumResolve.witnesses (PartitionSum.output p))

def reduction : ParsimoniousReduction problem NumericILP.sumProblem where
  map := output
  witnesses := witnesses

theorem count_eq (p : Instance) :
    CountCubes.count (NumericILP.sumTruth (output p))=CountCubes.count (PartitionCore.truth p.items) :=
  (SumResolve.count_eq (PartitionSum.output p)).trans (PartitionSum.count_eq p)

def payload (p : Instance) : Nat := SumNormalize.payload (output p)

theorem reference_dominance (p : Instance) : (output p).n≤(PartitionSum.output p).n ∧
    (output p).itemBits≤(PartitionSum.output p).itemBits ∧
    (output p).targetBits≤(PartitionSum.output p).targetBits ∧ payload p≤PartitionSum.payload p :=
  SumResolve.dominance (PartitionSum.output p)

theorem payload_bound (p : Instance) : payload p≤p.n*p.itemBits+(p.n+p.itemBits) :=
  Nat.le_trans (reference_dominance p).2.2.2 (PartitionSum.payload_bound p)

theorem variables_bound (p : Instance) : (output p).n≤p.n := by
  have base : (PartitionSum.output p).n≤p.n := by rw [PartitionSum.variables];split <;> omega
  exact Nat.le_trans (reference_dominance p).1 base

theorem raw_count_recovery (p : Instance) : CountCubes.count (PartitionCore.raw p.items)=
    CountCubes.count (NumericILP.sumTruth (output p))*(if p.n=0 then 1 else 2) := by
  rw [count_eq]
  rw [← PartitionSum.count_eq p]
  exact PartitionSum.raw_count_recovery p

theorem fields (p : Instance) :
    (output p).itemBits=UnsignedFields.field (SumNormalize.itemData (output p)) ∧
    (output p).targetBits=BinaryWidths.width (output p).target :=
  SumResolve.packed_fields (PartitionSum.output p)

theorem parameters (p : Instance) :
    (output p).n=(if SumResolve.mass (PartitionSum.output p)<(PartitionSum.output p).target
      then 0 else (PartitionSum.output p).n) ∧
    SumNormalize.itemData (output p)=(if SumResolve.mass (PartitionSum.output p)<(PartitionSum.output p).target
      then [] else SumNormalize.itemData (PartitionSum.output p)) ∧
    (output p).target=(if SumResolve.mass (PartitionSum.output p)<(PartitionSum.output p).target
      then 1 else SumNormalize.newTarget (PartitionSum.output p)) ∧
    (output p).itemBits=BinaryWidths.width (UnsignedFields.maximum (SumNormalize.itemData (output p))) ∧
    (output p).targetBits=BinaryWidths.width (output p).target ∧
    payload p=(output p).n*(output p).itemBits+(output p).targetBits := by
  have field := (fields p).1.trans (UnsignedFields.field_eq_width_maximum _)
  refine ⟨?_,?_,?_,field,(fields p).2,rfl⟩
  all_goals
    unfold output
    by_cases large : SumResolve.mass (PartitionSum.output p)<(PartitionSum.output p).target
    · rw [SumResolve.output_large _ large,ite_eq_left large]
      rfl
    · rw [SumResolve.output_small _ large,ite_eq_right large]
      rfl

theorem fields_minimum (p : Instance) (bA bT : Nat) (positiveA : 0<bA) (positiveT : 0<bT)
    (fitA : ∀ i, (output p).items i<2^bA) (fitT : (output p).target<2^bT) :
    (output p).itemBits≤bA ∧ (output p).targetBits≤bT := by
  rw [(fields p).1,(fields p).2]
  refine ⟨UnsignedFields.minimum _ bA positiveA ?_,BinaryWidths.minimum _ bT positiveT fitT⟩
  intro value member
  obtain ⟨i,_,same⟩ := List.mem_map.mp member
  subst value
  exact fitA i

theorem normalization_fixed (p : Instance) : SumResolve.output (output p)=output p :=
  SumResolve.idempotent (PartitionSum.output p)

end NPFormal.PartitionPacked
