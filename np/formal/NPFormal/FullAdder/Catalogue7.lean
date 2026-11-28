import NPFormal.FullAdder.Catalogue7.Reflection0
import NPFormal.FullAdder.Catalogue7.Reflection1
import NPFormal.FullAdder.Catalogue7.Reflection2
import NPFormal.FullAdder.Catalogue7.Reflection3
import NPFormal.FullAdder.Catalogue7.Reflection4
import NPFormal.FullAdder.Catalogue7.Reflection5
import NPFormal.FullAdder.Catalogue7.Reflection6
import NPFormal.FullAdder.Catalogue7.Reflection7
import NPFormal.FullAdder.Catalogue7.Reflection8
import NPFormal.FullAdder.Catalogue7.Reflection9
import NPFormal.FullAdder.Catalogue7.Reflection10
import NPFormal.FullAdder.Catalogue7.Reflection11
import NPFormal.FullAdder.Catalogue7.Reflection12
import NPFormal.FullAdder.Catalogue7.Reflection13
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.FullAdder.Catalogue7
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem reflected : BoundedCatalogue.reflection .cnf worlds holds weight 379 3 represent = true := by
  rw [BoundedCatalogue.reflection,BoundedCatalogue.rawRows]
  simp only [List.all_cons,List.all_flatMap,List.all_map]
  change (BoundedCatalogue.rowCheck .cnf worlds holds weight 379 represent [] &&
    ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩,⟨⟨5,by decide⟩,false⟩,⟨⟨5,by decide⟩,true⟩,⟨⟨6,by decide⟩,false⟩,⟨⟨6,by decide⟩,true⟩]).all slice) = true
  simp only [emptyChecked,List.all_cons,List.all_nil,Bool.true_and,Bool.and_true,slice0,slice1,slice2,slice3,slice4,slice5,slice6,slice7,slice8,slice9,slice10,slice11,slice12,slice13]
end NPFormal.FullAdder.Catalogue7
