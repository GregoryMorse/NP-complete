import NPFormal.TripleCatalogues.AnchoredNAE5.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem AnchoredNAE5Slice8 : semanticSlice .nae AnchoredNAE5Worlds AnchoredNAE5Holds 61 AnchoredNAE5Represent (⟨⟨4,by decide⟩,false⟩) = true := by decide +kernel
theorem AnchoredNAE5Slice9 : semanticSlice .nae AnchoredNAE5Worlds AnchoredNAE5Holds 61 AnchoredNAE5Represent (⟨⟨4,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
