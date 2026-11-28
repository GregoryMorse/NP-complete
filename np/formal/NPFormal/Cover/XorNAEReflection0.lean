import NPFormal.Cover.XorNAEData
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.CoverExamples
open CoverChecker GadgetSubstitution TemplateBridge
/- Kernel-checked cover traces and exhaustive signed-triple reflection.
The generic bridge states the remaining canonical matrix binding. -/
theorem xorNAESlice0 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨0,by decide⟩,false⟩) = true := by decide +kernel
theorem xorNAESlice1 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨0,by decide⟩,true⟩) = true := by decide +kernel
theorem xorNAESlice2 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨1,by decide⟩,false⟩) = true := by decide +kernel
theorem xorNAESlice3 : reflectionSlice .nae xorNAESelected xorNAEBad xorNAEKills 48 xorNAERepresent (⟨⟨1,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.CoverExamples
