import NPFormal.TripleCatalogues.AnchoredNAE5.Data
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem AnchoredNAE5Slice4 : semanticSlice .nae AnchoredNAE5Worlds AnchoredNAE5Holds 61 AnchoredNAE5Represent (⟨⟨2,by decide⟩,false⟩) = true := by decide +kernel
theorem AnchoredNAE5Slice5 : semanticSlice .nae AnchoredNAE5Worlds AnchoredNAE5Holds 61 AnchoredNAE5Represent (⟨⟨2,by decide⟩,true⟩) = true := by decide +kernel
theorem AnchoredNAE5Slice6 : semanticSlice .nae AnchoredNAE5Worlds AnchoredNAE5Holds 61 AnchoredNAE5Represent (⟨⟨3,by decide⟩,false⟩) = true := by decide +kernel
theorem AnchoredNAE5Slice7 : semanticSlice .nae AnchoredNAE5Worlds AnchoredNAE5Holds 61 AnchoredNAE5Represent (⟨⟨3,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.TripleCatalogues
