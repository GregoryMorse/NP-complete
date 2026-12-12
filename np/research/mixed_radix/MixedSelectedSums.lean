import NPFormal.Numeric.MixedRadix
import NPFormal.Numeric.SelectedSums
import NPFormal.GraphMap.OrderedIncidenceCounts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MixedSelectedSums
open LinearPairs

/-- Use the emitted order to index a finite item catalogue. -/
def orderedIndex {A : Type} [BEq A] [LawfulBEq A] (entries : Enumeration A) :
    WitnessEquiv A (Fin entries.values.length) where
  encode a := ⟨entries.values.idxOf a,List.idxOf_lt_length_of_mem (entries.complete a)⟩
  decode i := entries.values.get i
  decode_encode _ := List.getElem_idxOf _
  encode_decode i := Fin.ext (entries.nodup.idxOf_getElem i.val i.isLt)

theorem fiber {A : Type} {B : A → Type} [DecidableEq A]
    (left : Enumeration A) (rows : ∀ i,Enumeration (B i)) (key : A)
    (coeff : ∀ i,B i → Nat) (w : Sigma B → Bool) :
    naturalValue (OrderedIncidenceCounts.sigmaEnumeration left rows).values
      (fun x => if x.1=key then coeff x.1 x.2 else 0) w =
      naturalValue (rows key).values (coeff key) (fun b => w ⟨key,b⟩) := by
  let total := naturalValue (rows key).values (coeff key) (fun b => w ⟨key,b⟩)
  have blocks (xs : List A) :
      naturalValue (xs.flatMap (fun i => (rows i).values.map (Sigma.mk i)))
        (fun x => if x.1=key then coeff x.1 x.2 else 0) w =
        naturalValue xs (fun i => if i=key then total else 0) (fun _ => true) := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      rw [List.flatMap_cons,SelectedSums.appended,SelectedSums.mapped,ih]
      by_cases same : i=key
      · subst i
        simp [total,naturalValue]
      · simp [same,naturalValue,List.map_const']
  rw [OrderedIncidenceCounts.sigmaEnumeration,blocks,SelectedSums.point _ left.nodup]
  simp [left.complete,total]

theorem selected {A : Type} {n : Nat} (radix : Fin n → Nat) (entries : List A)
    (digit : A → Fin n → Nat) (w : A → Bool) :
    MixedRadix.value radix (fun i => naturalValue entries (fun a => digit a i) w) =
      naturalValue entries (fun a => MixedRadix.value radix (digit a)) w := by
  induction entries with
  | nil => exact MixedRadix.zeroes radix
  | cons a rest ih =>
    cases flag : w a with
    | false => simpa [naturalValue,flag] using ih
    | true =>
      simp only [naturalValue,List.map_cons,List.sum_cons,flag,ite_true]
      exact (MixedRadix.add radix _ _).trans (congrArg (MixedRadix.value radix (digit a) + ·) ih)

theorem weight {n m : Nat} (radix : Fin m → Nat) (digits : Fin n → Fin m → Nat)
    (w : Fin n → Bool) :
    PartitionCore.weight (fun i => MixedRadix.value radix (digits i)) w =
      MixedRadix.value radix (fun j => PartitionCore.weight (fun i => digits i j) w) :=
  (selected radix (List.finRange n) digits w).symm

end NPFormal.MixedSelectedSums
