import NPFormal.Cover.XorNAEData
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.CoverExamples
open CoverChecker GadgetSubstitution TemplateBridge
/- Kernel-checked cover traces and exhaustive signed-triple reflection.
The generic bridge states the remaining canonical matrix binding. -/
theorem xorNAESlice8 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨4,by decide⟩,false⟩) = true := by decide +kernel
theorem xorNAESlice9 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨4,by decide⟩,true⟩) = true := by decide +kernel
theorem xorNAESlice10 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨5,by decide⟩,false⟩) = true := by decide +kernel
theorem xorNAESlice11 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨5,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.CoverExamples
