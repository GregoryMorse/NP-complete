import NPFormal.Cover.OrNAEData
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.CoverExamples
open CoverChecker GadgetSubstitution TemplateBridge
/- Kernel-checked cover traces and exhaustive signed-triple reflection.
The generic bridge states the remaining canonical matrix binding. -/
theorem orNAESlice8 : reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent (⟨⟨4,by decide⟩,false⟩) = true := by decide +kernel
theorem orNAESlice9 : reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent (⟨⟨4,by decide⟩,true⟩) = true := by decide +kernel
theorem orNAESlice10 : reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent (⟨⟨5,by decide⟩,false⟩) = true := by decide +kernel
theorem orNAESlice11 : reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent (⟨⟨5,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.CoverExamples
