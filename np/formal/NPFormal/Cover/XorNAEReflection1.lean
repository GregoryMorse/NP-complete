import NPFormal.Cover.XorNAEData
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.CoverExamples
open CoverChecker GadgetSubstitution TemplateBridge
/- Kernel-checked cover traces and exhaustive signed-triple reflection.
The generic bridge states the remaining canonical matrix binding. -/
theorem xorNAESlice4 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨2,by decide⟩,false⟩) = true := by decide +kernel
theorem xorNAESlice5 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨2,by decide⟩,true⟩) = true := by decide +kernel
theorem xorNAESlice6 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨3,by decide⟩,false⟩) = true := by decide +kernel
theorem xorNAESlice7 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨3,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.CoverExamples
