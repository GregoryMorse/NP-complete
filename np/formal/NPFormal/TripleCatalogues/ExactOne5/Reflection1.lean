import NPFormal.TripleCatalogues.ExactOne5.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne5Slice4 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨2,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne5Slice5 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨2,by decide⟩,true⟩) = true := by decide +kernel
theorem ExactOne5Slice6 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨3,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne5Slice7 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨3,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
