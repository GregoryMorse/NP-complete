import NPFormal.TripleCatalogues.ExactOne4.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne4Slice0 : semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent (⟨⟨0,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne4Slice1 : semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent (⟨⟨0,by decide⟩,true⟩) = true := by decide +kernel
theorem ExactOne4Slice2 : semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent (⟨⟨1,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne4Slice3 : semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent (⟨⟨1,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
