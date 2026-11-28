import NPFormal.Cover.XorNAEReflection0
import NPFormal.Cover.XorNAEReflection1
import NPFormal.Cover.XorNAEReflection2
import NPFormal.Cover.XorNAEReflection3
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.CoverExamples
open CoverChecker GadgetSubstitution TemplateBridge
/- Kernel-checked cover traces and exhaustive signed-triple reflection.
The generic bridge states the remaining canonical matrix binding. -/
theorem xorNAEReflection : reflection .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent = true := by
  change ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩,⟨⟨5,by decide⟩,false⟩,⟨⟨5,by decide⟩,true⟩,⟨⟨6,by decide⟩,false⟩,⟨⟨6,by decide⟩,true⟩,⟨⟨7,by decide⟩,false⟩,⟨⟨7,by decide⟩,true⟩]).all (reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,xorNAESlice0,xorNAESlice1,xorNAESlice2,xorNAESlice3,xorNAESlice4,xorNAESlice5,xorNAESlice6,xorNAESlice7,xorNAESlice8,xorNAESlice9,xorNAESlice10,xorNAESlice11,xorNAESlice12,xorNAESlice13,xorNAESlice14,xorNAESlice15]
theorem xorNAEFormulaLower (rows : Formula (Fin 8))
    (arity : ∀ row ∈ rows, row.length = 3)
    (valid : ∀ u ∈ xorNAESelected, evaluate .nae rows (world 8 u) = true)
    (invalid : ∀ u ∈ xorNAEBad, evaluate .nae rows (world 8 u) = false) : 8 ≤ rows.length :=
  lower_bound .nae xorNAESelected xorNAEBad xorNAEKills 48 8 xorNAERepresent xorNAEReflection xorNAETrace xorNAEChecked rows arity valid invalid
end NPFormal.CoverExamples
