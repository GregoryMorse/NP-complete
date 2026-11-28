import NPFormal.Numeric.NumericTable
import NPFormal.PartitionSum
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.CachedNumeric
open PartitionCore NumericILP

@[noinline]
def sum (p : SumInstance) : SumInstance :=
  let table := ((List.finRange p.n).map p.items).toArray
  {n := p.n
   items := fun i => table[i.val]'(by simpa only [table,List.size_toArray,List.length_map,List.length_finRange] using i.isLt)
   target := p.target
   itemBits := p.itemBits
   targetBits := p.targetBits
   itemBitsPositive := p.itemBitsPositive
   targetBitsPositive := p.targetBitsPositive
   itemsFit i := by
     change NumericTable.cache p.items i<2^p.itemBits
     rw [NumericTable.cache_eq]
     exact p.itemsFit i
   targetFits := p.targetFits}

@[noinline]
def partition (p : PartitionSum.Instance) : PartitionSum.Instance :=
  let table := ((List.finRange p.n).map p.items).toArray
  {n := p.n
   items := fun i => table[i.val]'(by simpa only [table,List.size_toArray,List.length_map,List.length_finRange] using i.isLt)
   itemBits := p.itemBits
   itemBitsPositive := p.itemBitsPositive
   itemsFit i := by
     change NumericTable.cache p.items i<2^p.itemBits
     rw [NumericTable.cache_eq]
     exact p.itemsFit i
   itemsPositive i := by
     change 0<NumericTable.cache p.items i
     rw [NumericTable.cache_eq]
     exact p.itemsPositive i}

theorem sum_truth (p : SumInstance) (w : Fin p.n → Bool) : sumTruth (sum p) w=sumTruth p w := by
  change decide (weight (NumericTable.cache p.items) w=p.target)=decide (weight p.items w=p.target)
  rw [NumericTable.cache_eq]

theorem partition_truth (p : PartitionSum.Instance) (w : Fin p.n → Bool) :
    truth (partition p).items w=truth p.items w := by
  change truth (NumericTable.cache p.items) w=truth p.items w
  rw [NumericTable.cache_eq]

theorem partition_raw (p : PartitionSum.Instance) (w : Fin p.n → Bool) :
    raw (partition p).items w=raw p.items w := by
  change raw (NumericTable.cache p.items) w=raw p.items w
  rw [NumericTable.cache_eq]

def sumWitnesses (p : SumInstance) : WitnessEquiv (Solutions sumProblem p) (Solutions sumProblem (sum p)) :=
  (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => by
    change sumTruth p w=true ↔ sumTruth (sum p) w=true
    rw [sum_truth])

def partitionWitnesses (p : PartitionSum.Instance) :
    WitnessEquiv (Solutions PartitionSum.problem p) (Solutions PartitionSum.problem (partition p)) :=
  (WitnessEquiv.refl (Fin p.n → Bool)).restrict _ _ (fun w => by
    change truth p.items w=true ↔ truth (partition p).items w=true
    rw [partition_truth])

theorem sum_count (p : SumInstance) : CountCubes.count (sumTruth (sum p))=CountCubes.count (sumTruth p) :=
  congrArg CountCubes.count (funext (sum_truth p))

theorem partition_count (p : PartitionSum.Instance) :
    CountCubes.count (truth (partition p).items)=CountCubes.count (truth p.items) :=
  congrArg CountCubes.count (funext (partition_truth p))

theorem raw_count (p : PartitionSum.Instance) :
    CountCubes.count (raw (partition p).items)=CountCubes.count (raw p.items) :=
  congrArg CountCubes.count (funext (partition_raw p))

end NPFormal.CachedNumeric
