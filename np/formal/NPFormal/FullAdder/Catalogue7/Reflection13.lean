import NPFormal.FullAdder.Catalogue7.Reflection13Part0
import NPFormal.FullAdder.Catalogue7.Reflection13Part1
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.FullAdder.Catalogue7
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem slice13 : slice (⟨⟨6,by decide⟩,true⟩) = true := by
  unfold slice
  rw [BoundedCatalogue.rawRows_all_succ]
  have head : BoundedCatalogue.rowCheck .cnf worlds holds weight 379 represent [⟨⟨6,by decide⟩,true⟩] = true := by decide +kernel
  have rest : (literals 7).all (fun b => (BoundedCatalogue.rawRows 7 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 379 represent ((⟨⟨6,by decide⟩,true⟩)::b::row))) = true := by
    exact BoundedCatalogue.all_split (fun b => (BoundedCatalogue.rawRows 7 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 379 represent ((⟨⟨6,by decide⟩,true⟩)::b::row)))
      (literals 7) [⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩] [⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩,⟨⟨5,by decide⟩,false⟩,⟨⟨5,by decide⟩,true⟩,⟨⟨6,by decide⟩,false⟩,⟨⟨6,by decide⟩,true⟩]
      (by rfl) slice13Part0 slice13Part1
  exact Eq.mpr (Bool.and_eq_true _ _) (And.intro head rest)
end NPFormal.FullAdder.Catalogue7
