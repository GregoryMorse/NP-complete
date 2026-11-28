import NPFormal.ParityBounds
import NPFormal.SumBit
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.ParityNative
open GadgetSubstitution FunctionalBlocks

def permutation : WitnessEquiv (Fin 5) (Fin 5) where
  encode i := if i=3 then 4 else if i=4 then 3 else i
  decode i := if i=3 then 4 else if i=4 then 3 else i
  decode_encode := by decide +kernel
  encode_decode := by decide +kernel

def a : Signed (Fin 3) := ⟨0,true⟩
def b : Signed (Fin 3) := ⟨1,true⟩
def c : Signed (Fin 3) := ⟨2,true⟩

theorem rows_equal : FiniteCNF.reindex permutation (Program.rows (SumBit.compile a b c))=
    ParityBounds.construction := by rfl

theorem parameters : (Program.rows (SumBit.compile a b c)).length=8 ∧
    ((Program.rows (SumBit.compile a b c)).map List.length).sum=24 := ⟨rfl,rfl⟩

end NPFormal.ParityNative
