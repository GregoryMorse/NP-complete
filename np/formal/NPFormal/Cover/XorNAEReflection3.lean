import NPFormal.Cover.XorNAEData
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.CoverExamples
open CoverChecker GadgetSubstitution TemplateBridge
/- Kernel-checked cover traces and exhaustive signed-triple reflection.
The generic bridge states the remaining canonical matrix binding. -/
theorem xorNAESlice12 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨6,by decide⟩,false⟩) = true := by decide +kernel
theorem xorNAESlice13 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨6,by decide⟩,true⟩) = true := by decide +kernel
theorem xorNAESlice14 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨7,by decide⟩,false⟩) = true := by decide +kernel
theorem xorNAESlice15 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨7,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.CoverExamples
