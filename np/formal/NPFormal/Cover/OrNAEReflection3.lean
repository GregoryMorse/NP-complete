import NPFormal.Cover.OrNAEData
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.CoverExamples
open CoverChecker GadgetSubstitution TemplateBridge
/- Kernel-checked cover traces and exhaustive signed-triple reflection.
The generic bridge states the remaining canonical matrix binding. -/
theorem orNAESlice12 : reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent (⟨⟨6,by decide⟩,false⟩) = true := by decide +kernel
theorem orNAESlice13 : reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent (⟨⟨6,by decide⟩,true⟩) = true := by decide +kernel
theorem orNAESlice14 : reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent (⟨⟨7,by decide⟩,false⟩) = true := by decide +kernel
theorem orNAESlice15 : reflectionSlice .nae orNAESelected orNAEBad orNAEKills 48 orNAERepresent (⟨⟨7,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.CoverExamples
