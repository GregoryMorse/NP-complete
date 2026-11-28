import NPFormal.HalfAdder.Catalogue4.Data
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.HalfAdder.Catalogue4
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem slice3 : slice (⟨⟨1,by decide⟩,true⟩) = true := by decide +kernel
end NPFormal.HalfAdder.Catalogue4
