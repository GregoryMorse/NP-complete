import NPFormal.HalfAdder.Catalogue5.Slice6Part0
import NPFormal.HalfAdder.Catalogue5.Slice6Part1
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.HalfAdder.Catalogue5
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem slice6Suffix1 : ([⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩]).all (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨3,by decide⟩,false⟩)::b::row))) = true := by
  exact slice6Part1
theorem slice6Suffix0 : ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩]).all (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨3,by decide⟩,false⟩)::b::row))) = true := by
  exact BoundedCatalogue.all_split (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨3,by decide⟩,false⟩)::b::row))) [⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩] [⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩] [⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩] (by rfl) slice6Part0 slice6Suffix1
theorem slice6 : slice (⟨⟨3,by decide⟩,false⟩) = true := by
  unfold slice
  rw [BoundedCatalogue.rawRows_all_succ]
  have head : BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent [⟨⟨3,by decide⟩,false⟩] = true := by decide +kernel
  have rest : (literals 5).all (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨3,by decide⟩,false⟩)::b::row))) = true := by
    exact slice6Suffix0
  exact Eq.mpr (Bool.and_eq_true _ _) (And.intro head rest)
end NPFormal.HalfAdder.Catalogue5
