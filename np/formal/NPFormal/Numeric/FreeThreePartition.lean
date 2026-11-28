import NPFormal.Numeric.FreeThreePartitionCore
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FreeThreePartition
open PartitionCore NumericILP

theorem count_eight (a : Fin 7 → Nat) (same : a=items) : CountCubes.count (truth a)=8 := by
  let identity := (WitnessEquiv.refl (Fin 7 → Bool)).restrict
    (fun w => truth items w=true) (fun w => truth a w=true) (fun _ => by rw [same];rfl)
  let e : WitnessEquiv (Fin 3 → Bool) {w : Fin 7 → Bool // truth a w=true} :=
    freeWitnesses.trans identity
  exact count_free (n:=7) (k:=3) (truth a) e

theorem raw_count_sixteen (a : Fin 7 → Nat) (same : a=items) : CountCubes.count (raw a)=16 := by
  exact (PartitionCore.raw_count (n:=6) a).trans (congrArg (fun n => n*2) (count_eight a same))

theorem parameters : output.n=7 ∧ output.itemBits=2 ∧ output.n*output.itemBits=14 := by
  exact ⟨rfl,rfl,rfl⟩

theorem fields_minimum (bits : Nat) (positiveBits : 0<bits) (fit : ∀ i,items i<2^bits) :
    output.itemBits≤bits := by
  have capacity := fit ⟨5,by decide⟩
  simp only [items] at capacity
  change 3<2^bits at capacity
  have bound := BinaryWidths.minimum 3 bits positiveBits capacity
  have width : BinaryWidths.width 3=2 := by simp [BinaryWidths.width,ORRecurrence.digits]
  rw [width] at bound
  exact bound

theorem composed_reference_strict : output.n*output.itemBits<
    FreeThree.partition.n*FreeThree.partition.itemBits := by
  rw [parameters.2.2,FreeThree.partition_parameters.2.2]
  decide

end NPFormal.FreeThreePartition
