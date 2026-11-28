import NPFormal.TripleCatalogues.AnchoredNAE4.Reflection0
import NPFormal.TripleCatalogues.AnchoredNAE4.Reflection1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem AnchoredNAE4Reflected : semanticReflection .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent = true := by
  change ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩]).all (semanticSlice .nae AnchoredNAE4Worlds AnchoredNAE4Holds 29 AnchoredNAE4Represent) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,AnchoredNAE4Slice0,AnchoredNAE4Slice1,AnchoredNAE4Slice2,AnchoredNAE4Slice3,AnchoredNAE4Slice4,AnchoredNAE4Slice5,AnchoredNAE4Slice6,AnchoredNAE4Slice7]
end NPFormal.TripleCatalogues
