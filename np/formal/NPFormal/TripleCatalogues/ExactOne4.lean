import NPFormal.TripleCatalogues.ExactOne4.Reflection0
import NPFormal.TripleCatalogues.ExactOne4.Reflection1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne4Reflected : semanticReflection .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent = true := by
  change ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩]).all (semanticSlice .exactOne ExactOne4Worlds ExactOne4Holds 65 ExactOne4Represent) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,ExactOne4Slice0,ExactOne4Slice1,ExactOne4Slice2,ExactOne4Slice3,ExactOne4Slice4,ExactOne4Slice5,ExactOne4Slice6,ExactOne4Slice7]
end NPFormal.TripleCatalogues
