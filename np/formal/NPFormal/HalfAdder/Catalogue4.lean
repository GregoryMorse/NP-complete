import NPFormal.HalfAdder.Catalogue4.Slice0
import NPFormal.HalfAdder.Catalogue4.Slice1
import NPFormal.HalfAdder.Catalogue4.Slice2
import NPFormal.HalfAdder.Catalogue4.Slice3
import NPFormal.HalfAdder.Catalogue4.Slice4
import NPFormal.HalfAdder.Catalogue4.Slice5
import NPFormal.HalfAdder.Catalogue4.Slice6
import NPFormal.HalfAdder.Catalogue4.Slice7
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.HalfAdder.Catalogue4
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem reflected : BoundedCatalogue.reflection .cnf worlds holds weight 65 3 represent = true := by
  rw [BoundedCatalogue.reflection,BoundedCatalogue.rawRows]
  simp only [List.all_cons,List.all_flatMap,List.all_map]
  change (BoundedCatalogue.rowCheck .cnf worlds holds weight 65 represent [] &&
    ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩]).all slice) = true
  simp only [emptyChecked,List.all_cons,List.all_nil,Bool.true_and,Bool.and_true,slice0,slice1,slice2,slice3,slice4,slice5,slice6,slice7]
end NPFormal.HalfAdder.Catalogue4
