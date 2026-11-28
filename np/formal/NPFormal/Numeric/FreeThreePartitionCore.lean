import NPFormal.Numeric.FreeThree
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FreeThreePartition
open PartitionCore NumericILP

@[irreducible]
def items (i : Fin 7) : Nat := if i.val<2 then 1 else if i.val<5 then 2 else 3

theorem positive : ∀ i,0<items i := by unfold items;decide

def output : PartitionSum.Instance where
  n := 7
  items := items
  itemBits := 2
  itemBitsPositive := by decide
  itemsFit := by unfold items;decide
  itemsPositive := positive

def masks : List Nat := [30,44,52,56,76,84,88,98]

def encodeCode (u : Fin 8) : Fin 128 := ⟨masks.getD u.val 0,by
  have checked : ∀ u : Fin 8,masks.getD u.val 0<128 := by decide
  exact checked u⟩

def decodeCode (u : Fin 128) : Fin 8 := ⟨masks.idxOf u.val%8,Nat.mod_lt _ (by decide)⟩

def codedTruth (u : Fin 128) : Bool := truth output.items ((BitCodes.equivalence 7).decode u)

theorem encode_valid (u : Fin 8) : codedTruth (encodeCode u)=true := by
  have checked : ∀ u : Fin 8,codedTruth (encodeCode u)=true := by
    change ∀ u : Fin 8,truth items ((BitCodes.equivalence 7).decode (encodeCode u))=true
    unfold items
    decide
  exact checked u

theorem source_inverse (u : Fin 8) : decodeCode (encodeCode u)=u := by
  have checked : ∀ u : Fin 8,decodeCode (encodeCode u)=u := by decide
  exact checked u

theorem target_inverse (u : Fin 128) (accepted : codedTruth u=true) : encodeCode (decodeCode u)=u := by
  have checked : ∀ u : Fin 128,codedTruth u=true → encodeCode (decodeCode u)=u := by
    change ∀ u : Fin 128,truth items ((BitCodes.equivalence 7).decode u)=true → encodeCode (decodeCode u)=u
    unfold items
    decide
  exact checked u accepted

def codedWitnesses : WitnessEquiv (Fin 8) {u : Fin 128 // codedTruth u=true} where
  encode u := ⟨encodeCode u,encode_valid u⟩
  decode u := decodeCode u.val
  decode_encode := source_inverse
  encode_decode u := Subtype.ext (target_inverse u.val u.property)

def coding : WitnessEquiv (Solutions PartitionSum.problem output) {u : Fin 128 // codedTruth u=true} :=
  (BitCodes.equivalence 7).restrict _ _ (fun w => by
    change truth output.items w=true ↔ truth output.items
      ((BitCodes.equivalence 7).decode ((BitCodes.equivalence 7).encode w))=true
    rw [(BitCodes.equivalence 7).decode_encode])

def freeWitnesses : WitnessEquiv (Fin 3 → Bool) (Solutions PartitionSum.problem output) :=
  ((BitCodes.equivalence 3).trans codedWitnesses).trans coding.symm

def witnesses : WitnessEquiv (Solutions sumProblem FreeThree.source) (Solutions PartitionSum.problem output) :=
  FreeThree.sourceFree.symm.trans freeWitnesses

theorem count_free {n k : Nat} (predicate : (Fin n → Bool) → Bool)
    (e : WitnessEquiv (Fin k → Bool) {w : Fin n → Bool // predicate w=true}) :
    CountCubes.count predicate=2^k :=
  (PartitionCore.count_of_equiv predicate e (CanonicalColumns.columns k)).trans
    (CanonicalColumns.columns_length k)

end NPFormal.FreeThreePartition
