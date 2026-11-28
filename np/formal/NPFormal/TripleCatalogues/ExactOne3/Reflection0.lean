import NPFormal.TripleCatalogues.ExactOne3.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne3Slice0 : semanticSlice .exactOne ExactOne3Worlds ExactOne3Holds 27 ExactOne3Represent (⟨⟨0,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne3Slice1 : semanticSlice .exactOne ExactOne3Worlds ExactOne3Holds 27 ExactOne3Represent (⟨⟨0,by decide⟩,true⟩) = true := by decide +kernel
theorem ExactOne3Slice2 : semanticSlice .exactOne ExactOne3Worlds ExactOne3Holds 27 ExactOne3Represent (⟨⟨1,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne3Slice3 : semanticSlice .exactOne ExactOne3Worlds ExactOne3Holds 27 ExactOne3Represent (⟨⟨1,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
