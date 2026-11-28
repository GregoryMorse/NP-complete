import NPFormal.TripleCatalogues.AnchoredNAE5.Reflection0
import NPFormal.TripleCatalogues.AnchoredNAE5.Reflection1
import NPFormal.TripleCatalogues.AnchoredNAE5.Reflection2
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem AnchoredNAE5Reflected : semanticReflection .nae AnchoredNAE5Worlds AnchoredNAE5Holds 61 AnchoredNAE5Represent = true := by
  change ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩]).all (semanticSlice .nae AnchoredNAE5Worlds AnchoredNAE5Holds 61 AnchoredNAE5Represent) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,AnchoredNAE5Slice0,AnchoredNAE5Slice1,AnchoredNAE5Slice2,AnchoredNAE5Slice3,AnchoredNAE5Slice4,AnchoredNAE5Slice5,AnchoredNAE5Slice6,AnchoredNAE5Slice7,AnchoredNAE5Slice8,AnchoredNAE5Slice9]
end NPFormal.TripleCatalogues
