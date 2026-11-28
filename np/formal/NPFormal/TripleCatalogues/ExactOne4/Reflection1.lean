import NPFormal.TripleCatalogues.ExactOne4.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne4Slice4 : semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent (⟨⟨2,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne4Slice5 : semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent (⟨⟨2,by decide⟩,true⟩) = true := by decide +kernel
theorem ExactOne4Slice6 : semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent (⟨⟨3,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne4Slice7 : semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent (⟨⟨3,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
