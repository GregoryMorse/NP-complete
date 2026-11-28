import NPFormal.FullAdder.Catalogue7.Data
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.FullAdder.Catalogue7
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem slice10Part0 : ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩]).all (fun b => (BoundedCatalogue.rawRows 7 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 379 represent ((⟨⟨5,by decide⟩,false⟩)::b::row))) = true := by decide +kernel
end NPFormal.FullAdder.Catalogue7
