import NPFormal.TripleCatalogues.ExactOne3.Reflection0
import NPFormal.TripleCatalogues.ExactOne3.Reflection1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
namespace NPFormal.TripleCatalogues
open GadgetSubstitution TemplateBridge RepresentationChecker CatalogueBridge
theorem ExactOne3Reflected : semanticReflection .exactOne ExactOne3Worlds ExactOne3Holds 27 ExactOne3Represent = true := by
  change ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩]).all (semanticSlice .exactOne ExactOne3Worlds ExactOne3Holds 27 ExactOne3Represent) = true
  simp only [List.all_cons,List.all_nil,Bool.true_and,ExactOne3Slice0,ExactOne3Slice1,ExactOne3Slice2,ExactOne3Slice3,ExactOne3Slice4,ExactOne3Slice5]
end NPFormal.TripleCatalogues
