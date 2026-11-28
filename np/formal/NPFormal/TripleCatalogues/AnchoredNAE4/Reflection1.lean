import NPFormal.TripleCatalogues.AnchoredNAE4.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem AnchoredNAE4Slice4 : semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent (⟨⟨2,by decide⟩,false⟩) = true := by decide +kernel
theorem AnchoredNAE4Slice5 : semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent (⟨⟨2,by decide⟩,true⟩) = true := by decide +kernel
theorem AnchoredNAE4Slice6 : semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent (⟨⟨3,by decide⟩,false⟩) = true := by decide +kernel
theorem AnchoredNAE4Slice7 : semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent (⟨⟨3,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
