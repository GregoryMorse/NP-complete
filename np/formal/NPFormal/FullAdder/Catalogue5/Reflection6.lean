import NPFormal.FullAdder.Catalogue5.Data
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.FullAdder.Catalogue5
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem slice6 : slice (⟨⟨3,by decide⟩,false⟩) = true := by decide +kernel
end NPFormal.FullAdder.Catalogue5
