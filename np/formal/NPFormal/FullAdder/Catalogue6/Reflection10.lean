import NPFormal.FullAdder.Catalogue6.Data
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.FullAdder.Catalogue6
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem slice10 : slice (⟨⟨5,by decide⟩,false⟩) = true := by decide +kernel
end NPFormal.FullAdder.Catalogue6
