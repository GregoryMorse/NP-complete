import NPFormal.TripleCatalogues.ExactOne3.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne3Slice4 : semanticSlice .exactOne ExactOne3Worlds ExactOne3Holds 27 ExactOne3Represent (⟨⟨2,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne3Slice5 : semanticSlice .exactOne ExactOne3Worlds ExactOne3Holds 27 ExactOne3Represent (⟨⟨2,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
