import NPFormal.TripleCatalogues.AnchoredNAE4.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem AnchoredNAE4Slice0 : semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent (⟨⟨0,by decide⟩,false⟩) = true := by decide +kernel
theorem AnchoredNAE4Slice1 : semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent (⟨⟨0,by decide⟩,true⟩) = true := by decide +kernel
theorem AnchoredNAE4Slice2 : semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent (⟨⟨1,by decide⟩,false⟩) = true := by decide +kernel
theorem AnchoredNAE4Slice3 : semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent (⟨⟨1,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
