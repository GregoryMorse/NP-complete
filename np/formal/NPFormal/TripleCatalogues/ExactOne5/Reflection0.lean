import NPFormal.TripleCatalogues.ExactOne5.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne5Slice0 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨0,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne5Slice1 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨0,by decide⟩,true⟩) = true := by decide +kernel
theorem ExactOne5Slice2 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨1,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne5Slice3 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨1,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
