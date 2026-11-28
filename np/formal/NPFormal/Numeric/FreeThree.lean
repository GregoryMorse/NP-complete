import NPFormal.Numeric.SumFields
import NPFormal.Numeric.BalancedMarkers
import NPFormal.BitCodes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FreeThree
open PartitionCore NumericILP

def source : SumInstance := SumFields.pack (fun _ : Fin 3 => 0) 0

def output : SumInstance := SumFields.pack (fun i : Fin 5 => if i.val=4 then 2 else 1) 3

def masks : List Nat := [14,13,11,7,17,18,20,24]

def encodeCode (u : Fin 8) : Fin 32 := ⟨masks.getD u.val 0,by
  have audited : ∀ u : Fin 8,masks.getD u.val 0<32 := by decide
  exact audited u⟩

def decodeCode (u : Fin 32) : Fin 8 := ⟨masks.idxOf u.val%8,Nat.mod_lt _ (by decide)⟩

def codedTruth (u : Fin 32) : Bool := sumTruth output ((BitCodes.equivalence 5).decode u)

theorem encode_valid (u : Fin 8) : codedTruth (encodeCode u)=true := by
  have audited : ∀ u : Fin 8,codedTruth (encodeCode u)=true := by decide
  exact audited u

theorem code_source_inverse (u : Fin 8) : decodeCode (encodeCode u)=u := by
  have audited : ∀ u : Fin 8,decodeCode (encodeCode u)=u := by decide
  exact audited u

theorem code_target_inverse (u : Fin 32) (accepted : codedTruth u=true) : encodeCode (decodeCode u)=u := by
  have audited : ∀ u : Fin 32,codedTruth u=true → encodeCode (decodeCode u)=u := by decide
  exact audited u accepted

def codedWitnesses : WitnessEquiv (Fin 8) {u : Fin 32 // codedTruth u=true} where
  encode u := ⟨encodeCode u,encode_valid u⟩
  decode u := decodeCode u.val
  decode_encode := code_source_inverse
  encode_decode u := Subtype.ext (code_target_inverse u.val u.property)

def coding : WitnessEquiv (Solutions sumProblem output) {u : Fin 32 // codedTruth u=true} :=
  (BitCodes.equivalence 5).restrict _ _ (fun w => by
    change sumTruth output w=true ↔ sumTruth output ((BitCodes.equivalence 5).decode ((BitCodes.equivalence 5).encode w))=true
    rw [(BitCodes.equivalence 5).decode_encode])

def freeWitnesses : WitnessEquiv (Fin 3 → Bool) (Solutions sumProblem output) :=
  ((BitCodes.equivalence 3).trans codedWitnesses).trans coding.symm

def sourceFree : WitnessEquiv (Fin 3 → Bool) (Solutions sumProblem source) where
  encode w := ⟨w,by
    apply decide_eq_true
    change weight (fun _ : Fin 3 => 0) w=0
    simp [weight,LinearPairs.naturalValue,List.finRange_succ]⟩
  decode w := w.val
  decode_encode _ := rfl
  encode_decode _ := Subtype.ext rfl

def witnesses : WitnessEquiv (Solutions sumProblem source) (Solutions sumProblem output) :=
  sourceFree.symm.trans freeWitnesses

theorem count_eight : CountCubes.count (sumTruth output)=8 := by
  have counted := count_of_equiv (sumTruth output) freeWitnesses (CanonicalColumns.columns 3)
  simpa only [CanonicalColumns.columns_length] using counted

theorem positive : ∀ i,0<output.items i := by decide

theorem parameters : output.n=5 ∧ output.target=3 ∧ output.itemBits=2 ∧ output.targetBits=2 ∧
    SumFields.payload output=12 := by
  have data : ((List.finRange output.n).map output.items)=[1,1,1,1,2] := by decide
  have items : output.itemBits=2 := by
    exact (congrArg UnsignedFields.field data).trans (by
      simp [UnsignedFields.field,BinaryWidths.one,BinaryWidths.two])
  have target : output.targetBits=2 := by
    change BinaryWidths.width 3=2
    simp [BinaryWidths.width,ORRecurrence.digits]
  exact ⟨rfl,rfl,items,target,by change 5*output.itemBits+output.targetBits=12;rw [items,target]⟩

theorem balanced : mass output.items=2*output.target := by decide

def partition : PartitionSum.Instance := BalancedMarkers.output output positive 2 (by decide)

def partitionWitnesses : WitnessEquiv (Solutions sumProblem source) (Solutions PartitionSum.problem partition) :=
  witnesses.trans (BalancedMarkers.witnesses output positive 2 (by decide) balanced)

theorem partition_count : CountCubes.count (truth partition.items)=8 :=
  (BalancedMarkers.count_eq output positive 2 (by decide) balanced).trans count_eight

theorem raw_partition_count : CountCubes.count (raw partition.items)=16 := by
  have factor := BalancedMarkers.raw_count_factor output positive 2 (by decide) balanced
  rw [count_eight] at factor
  exact factor

theorem partition_parameters : partition.n=7 ∧ partition.itemBits=3 ∧ partition.n*partition.itemBits=21 := by
  have fields := BalancedMarkers.parameters output positive 2 (by decide)
  change partition.n=7 ∧ partition.itemBits=3 ∧ _
  have dimension : partition.n=7 := rfl
  have width : partition.itemBits=3 := by
    change (BalancedMarkers.output output positive 2 (by decide)).itemBits=3
    rw [fields.2.2]
    have data : SumNormalize.itemData output=[1,1,1,1,2] := by decide
    rw [data]
    change BinaryWidths.width 4=3
    simp [BinaryWidths.width,ORRecurrence.digits]
  exact ⟨dimension,width,by rw [dimension,width]⟩

end NPFormal.FreeThree
