import NPFormal.Numeric.FreeThree
import NPFormal.Numeric.FreeCodes
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

namespace NPFormal.FreeThreeOneHot
open PartitionCore NumericILP

def output : SumInstance := SumFields.pack (fun _ : Fin 8 => 1) 1

def masks : List Nat := [1,2,4,8,16,32,64,128]

def encodeCode (u : Fin 8) : Fin 256 := ⟨masks.getD u.val 0,by
  have audited : ∀ u : Fin 8,masks.getD u.val 0<256 := by decide
  exact audited u⟩

def decodeCode (u : Fin 256) : Fin 8 := ⟨masks.idxOf u.val%8,Nat.mod_lt _ (by decide)⟩

def codedTruth (u : Fin 256) : Bool := sumTruth output ((BitCodes.equivalence 8).decode u)

theorem encode_valid (u : Fin 8) : codedTruth (encodeCode u)=true := by
  have audited : ∀ u : Fin 8,codedTruth (encodeCode u)=true := by decide
  exact audited u

theorem code_source_inverse (u : Fin 8) : decodeCode (encodeCode u)=u := by
  have audited : ∀ u : Fin 8,decodeCode (encodeCode u)=u := by decide
  exact audited u

theorem code_target_inverse (u : Fin 256) (accepted : codedTruth u=true) : encodeCode (decodeCode u)=u := by
  have audited : ∀ u : Fin 256,codedTruth u=true → encodeCode (decodeCode u)=u := by decide
  exact audited u accepted

def freeWitnesses : WitnessEquiv (Fin 3 → Bool) (Solutions sumProblem output) :=
  FreeCodes.free (sumTruth output) encodeCode decodeCode encode_valid code_source_inverse code_target_inverse

def witnesses : WitnessEquiv (Solutions sumProblem FreeThree.source) (Solutions sumProblem output) :=
  FreeThree.sourceFree.symm.trans freeWitnesses

theorem count_eight : CountCubes.count (sumTruth output)=8 := by
  have counted := count_of_equiv (sumTruth output) freeWitnesses (CanonicalColumns.columns 3)
  simpa only [CanonicalColumns.columns_length] using counted

theorem positive : ∀ i,0<output.items i := by decide

theorem parameters : output.n=8 ∧ output.target=1 ∧ output.itemBits=1 ∧ output.targetBits=1 ∧
    SumFields.payload output=9 := by
  have data : ((List.finRange output.n).map output.items)=[1,1,1,1,1,1,1,1] := by decide
  have items : output.itemBits=1 := (congrArg UnsignedFields.field data).trans (by
    simp [UnsignedFields.field,BinaryWidths.one])
  have target : output.targetBits=1 := BinaryWidths.one
  exact ⟨rfl,rfl,items,target,by change 8*output.itemBits+output.targetBits=9;rw [items,target]⟩

end NPFormal.FreeThreeOneHot
