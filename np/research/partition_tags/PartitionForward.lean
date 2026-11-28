import ReductionChoice
import ZeroBounds
import BalancedMarkers
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionForward
open PartitionCore NumericILP ReductionChoice

def payload (q : PartitionSum.Instance) : Nat := q.n*q.itemBits

/-- The candidates remain separately available; selection uses actual fields. -/
def positive (p : SumInstance) (weights : ∀ i,0<p.items i) :
    Candidate sumProblem PartitionSum.problem p :=
  if low : 2*p.target<mass p.items then
    ⟨SingleAnchor.lowOutput p weights low,SingleAnchor.lowOrdinary p weights low⟩
  else if high : mass p.items<2*p.target then
    ⟨SingleAnchor.highOutput p weights high,SingleAnchor.highOrdinary p weights high⟩
  else
    prefer payload
      ⟨AnchorPartition.output p weights,AnchorPartition.witnesses p weights⟩
      ⟨BalancedMarkers.output p weights 2 (by decide),
        BalancedMarkers.witnesses p weights 2 (by decide) (by omega)⟩

def expanded (p : SumInstance) : Candidate sumProblem PartitionSum.problem p :=
  let target := positive (ZeroSum.output p) (ZeroSum.positive_items p)
  ⟨target.destination,(ZeroSum.witnesses p).trans target.witnesses⟩

def impossible (p : SumInstance) (large : mass p.items<p.target) :
    Candidate sumProblem PartitionSum.problem p :=
  ⟨AnchorPartition.falsePartition,FiniteResolution.empty
    (fun w => SumResolve.oversized_rejects p large w.val w.property)
    (fun w => AnchorPartition.false_rejects w.val w.property)⟩

def candidate (p : SumInstance) : Candidate sumProblem PartitionSum.problem p :=
  if large : mass p.items<p.target then impossible p large
  else if empty : p.n=0 ∧ p.target=0 then
    ⟨SingleAnchor.emptyPartition,SingleAnchor.emptyOrdinary p empty.1 empty.2⟩
  else expanded p

def output (p : SumInstance) : PartitionSum.Instance := (candidate p).destination

def witnesses (p : SumInstance) :
    WitnessEquiv (Solutions sumProblem p) (Solutions PartitionSum.problem (output p)) :=
  (candidate p).witnesses

def reduction : ParsimoniousReduction sumProblem PartitionSum.problem :=
  ReductionChoice.reduction candidate

theorem count_eq (p : SumInstance) :
    CountCubes.count (truth (output p).items)=CountCubes.count (sumTruth p) := by
  have counted := count_of_equiv (truth (output p).items) (witnesses p)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (sumTruth p))
  exact counted.trans (FiniteModels.filterEnumeration_length (CanonicalColumns.columns p.n) (sumTruth p))

theorem raw_recovery (p : SumInstance) :
    CountCubes.count (raw (output p).items)=CountCubes.count (sumTruth p)*
      (if (output p).n=0 then 1 else 2) := by
  rw [← count_eq p]
  generalize output p=q
  rcases q with ⟨n,a,b,bPositive,fit,aPositive⟩
  cases n with
  | zero =>
    simp only [ite_true,Nat.mul_one]
    exact (PartitionCore.empty_counts a).1.trans (PartitionCore.empty_counts a).2.symm
  | succ n => simpa only [Nat.succ_ne_zero,ite_false] using raw_count a

theorem raw_division (p : SumInstance) :
    CountCubes.count (raw (output p).items)/(if (output p).n=0 then 1 else 2)=
      CountCubes.count (sumTruth p) := by
  rw [raw_recovery]
  split <;> omega

end NPFormal.PartitionForward
