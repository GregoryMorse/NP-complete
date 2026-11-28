import NPFormal.HalfAdder.Catalogue5.Slice1Part0
import NPFormal.HalfAdder.Catalogue5.Slice1Part1
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
set_option Elab.async false
namespace NPFormal.HalfAdder.Catalogue5
open GadgetSubstitution TemplateBridge RepresentationChecker
theorem slice1Suffix1 : ([⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩]).all (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨0,by decide⟩,true⟩)::b::row))) = true := by
  exact slice1Part1
theorem slice1Suffix0 : ([⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩]).all (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨0,by decide⟩,true⟩)::b::row))) = true := by
  exact BoundedCatalogue.all_split (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨0,by decide⟩,true⟩)::b::row))) [⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩,⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩] [⟨⟨0,by decide⟩,false⟩,⟨⟨0,by decide⟩,true⟩,⟨⟨1,by decide⟩,false⟩,⟨⟨1,by decide⟩,true⟩,⟨⟨2,by decide⟩,false⟩] [⟨⟨2,by decide⟩,true⟩,⟨⟨3,by decide⟩,false⟩,⟨⟨3,by decide⟩,true⟩,⟨⟨4,by decide⟩,false⟩,⟨⟨4,by decide⟩,true⟩] (by rfl) slice1Part0 slice1Suffix1
theorem slice1 : slice (⟨⟨0,by decide⟩,true⟩) = true := by
  unfold slice
  rw [BoundedCatalogue.rawRows_all_succ]
  have head : BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent [⟨⟨0,by decide⟩,true⟩] = true := by decide +kernel
  have rest : (literals 5).all (fun b => (BoundedCatalogue.rawRows 5 1).all (fun row => BoundedCatalogue.rowCheck .cnf worlds holds weight 131 represent ((⟨⟨0,by decide⟩,true⟩)::b::row))) = true := by
    exact slice1Suffix0
  exact Eq.mpr (Bool.and_eq_true _ _) (And.intro head rest)
end NPFormal.HalfAdder.Catalogue5
