import NPFormal.BitCodes
import NPFormal.FiniteModels
import NPFormal.CountCubes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.MaskColumns

/-- Direct bit-test functions avoid deep chains of appended-bit closures. -/
def columns (n : Nat) : Enumeration (Fin n → Bool) :=
  (finEnumeration (2^n)).map (BitCodes.equivalence n).symm

theorem length (n : Nat) : (columns n).values.length=2^n := by
  simp [columns,Enumeration.map,finEnumeration]

def count {n : Nat} (predicate : (Fin n → Bool) → Bool) : Nat :=
  ((columns n).values.filter predicate).length

theorem count_eq {n : Nat} (predicate : (Fin n → Bool) → Bool) : count predicate=CountCubes.count predicate := by
  classical
  letI : BEq {w : Fin n → Bool // predicate w=true} := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq {w : Fin n → Bool // predicate w=true} :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have counted := witness_count_eq (WitnessEquiv.refl {w : Fin n → Bool // predicate w=true})
    (FiniteModels.filterEnumeration (columns n) predicate)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) predicate)
  simpa only [FiniteModels.filterEnumeration_length,count,CountCubes.count] using counted

end NPFormal.MaskColumns
