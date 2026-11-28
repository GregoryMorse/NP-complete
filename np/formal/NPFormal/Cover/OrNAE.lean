import NPFormal.Cover.OrNAEReflection0
import NPFormal.Cover.OrNAEReflection1
import NPFormal.Cover.OrNAEReflection2
import NPFormal.Cover.OrNAEReflection3
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.CoverExamples
open CoverChecker GadgetSubstitution TemplateBridge
/- Kernel-checked cover traces and exhaustive signed-triple reflection.
The generic bridge states the remaining canonical matrix binding. -/
theorem orNAEReflection : reflection .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent = true := by
  change ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩,⟨⟨5,by decide⟩,false⟩,⟨⟨5,by decide⟩,true⟩,⟨⟨6,by decide⟩,false⟩,⟨⟨6,by decide⟩,true⟩,⟨⟨7,by decide⟩,false⟩,⟨⟨7,by decide⟩,true⟩]).all (reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,orNAESlice0,orNAESlice1,orNAESlice2,orNAESlice3,orNAESlice4,orNAESlice5,orNAESlice6,orNAESlice7,orNAESlice8,orNAESlice9,orNAESlice10,orNAESlice11,orNAESlice12,orNAESlice13,orNAESlice14,orNAESlice15]
theorem orNAEFormulaLower (rows : Formula (Fin 8))
    (arity : ∀ row ∈ rows, row.length = 3)
    (valid : ∀ u ∈ orNAESelected, evaluate .nae rows (world 8 u) = true)
    (invalid : ∀ u ∈ orNAEBad, evaluate .nae rows (world 8 u) = false) : 3 ≤ rows.length :=
  lower_bound .nae orNAESelected orNAEBad orNAEKills 48 3 orNAERepresent orNAEReflection orNAETrace orNAEChecked rows arity valid invalid
end NPFormal.CoverExamples
