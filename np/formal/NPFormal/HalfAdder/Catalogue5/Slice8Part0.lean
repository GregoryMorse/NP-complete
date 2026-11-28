import NPFormal.HalfAdder.Catalogue5.Data
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.HalfAdder.Catalogue5
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem slice8Part0 : ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩]).all (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨4,by decide⟩,false⟩)::b::row))) = true := by decide +kernel
end NPFormal.HalfAdder.Catalogue5
