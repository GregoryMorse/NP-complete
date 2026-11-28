import NPFormal.TripleCatalogues.ExactOne5.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne5Slice8 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨4,by decide⟩,false⟩) = true := by decide +kernel
theorem ExactOne5Slice9 : semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent (⟨⟨4,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
