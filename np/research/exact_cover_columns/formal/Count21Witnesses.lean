import Count21Payload
import NPFormal.CountedProjection
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

namespace NPFormal.Count21Witnesses
open ILPCountBounds Count21Payload

def castIndex {n m : Nat} (same : n=m) : WitnessEquiv (Fin n) (Fin m) where
  encode i := i.cast same
  decode j := j.cast same.symm
  decode_encode _ := Fin.ext rfl
  encode_decode _ := Fin.ext rfl

def reverseIndex {n : Nat} (i : Fin n) : Fin n := ⟨n-1-i.val,by have fit := i.isLt; omega⟩

theorem reverse_involutive {n : Nat} (i : Fin n) : reverseIndex (reverseIndex i)=i := by
  apply Fin.ext
  change n-1-(n-1-i.val)=i.val
  have fit := i.isLt
  omega

def reversal (n : Nat) : WitnessEquiv (Fin n) (Fin n) :=
  ⟨reverseIndex,reverseIndex,reverse_involutive,reverse_involutive⟩

/-- A complete target enumeration gives an ordinary executable rank map.
    Here it is used only on the fixed small targets. -/
def targetRank (p : BinaryILP.Instance) {m : Nat} (size : models p=m) :
    WitnessEquiv (Fin m) (Solutions BinaryILP.problem p) := by
  let decideWord := CanonicalColumns.columnDecidableEq p.n
  let equal (a b : Solutions BinaryILP.problem p) : Bool :=
    @decide ((a.val : Fin p.n → Bool)=b.val) (decideWord a.val b.val)
  letI : BEq (Solutions BinaryILP.problem p) := ⟨equal⟩
  letI : LawfulBEq (Solutions BinaryILP.problem p) :=
    { eq_of_beq := by
        intro a b h
        change equal a b=true at h
        exact Subtype.ext (@of_decide_eq_true _ (decideWord a.val b.val) h)
      rfl := by
        intro a
        change equal a a=true
        exact @decide_eq_true _ (decideWord a.val a.val) rfl }
  let entries := modelEnumeration p
  have length : entries.values.length=m := (modelEnumeration_length p).trans size
  exact (castIndex length.symm).trans entries.index.symm

def productCode : WitnessEquiv (Fin 21) (Solutions BinaryILP.problem exactProduct) :=
  (reversal 21).trans (targetRank exactProduct exact_attained.1)

def oneRowCode : WitnessEquiv (Fin 21) (Solutions BinaryILP.problem exactOneRow) :=
  targetRank exactOneRow exact_one_row_attained.1

def strictCode : WitnessEquiv (Fin 21 × Fin 3) (Solutions BinaryILP.problem (negativeOR 6)) :=
  (WitnessEquiv.finProduct 21 3 (by decide)).trans
    ((reversal 63).trans (targetRank (negativeOR 6) strict_attained.1))

end NPFormal.Count21Witnesses
