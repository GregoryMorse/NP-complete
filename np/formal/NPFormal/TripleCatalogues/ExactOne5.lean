import NPFormal.TripleCatalogues.ExactOne5.Reflection0
import NPFormal.TripleCatalogues.ExactOne5.Reflection1
import NPFormal.TripleCatalogues.ExactOne5.Reflection2
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne5Reflected : semanticReflection .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent = true := by
  change ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩]).all (semanticSlice .exactOne ExactOne5Worlds ExactOne5Holds 131 ExactOne5Represent) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,ExactOne5Slice0,ExactOne5Slice1,ExactOne5Slice2,ExactOne5Slice3,ExactOne5Slice4,ExactOne5Slice5,ExactOne5Slice6,ExactOne5Slice7,ExactOne5Slice8,ExactOne5Slice9]
end NPFormal.TripleCatalogues
