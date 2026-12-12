import DominationBlock
import SetCoverProbes
import NPFormal.Testing.ExactCoverRouteProbes
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DominationProbes
open DominatingCover CSPRouteProbes NumericRoutes

def graphCases : List (Nat × Nat × Int) :=
  [(0,0,0),(0,0,-1),(1,0,0),(1,0,1),(3,0,2),(3,3,1),(3,7,2)]

def extraGraphs : List (Nat × Nat × Int) :=
  [(4,33,2),(4,33,1),(3,7,-(2^127)),(3,3,2^127)]

def validDecidable (p : SubsetDuality.Instance) (w : Fin p.graph.n → Bool) : Decidable (valid p w) := by
  unfold valid dominates
  infer_instance

def domView (cases : List (Nat × Nat × Int)) : View problem := ofBoolean {
  width p := p.graph.n
  accepts p w := @decide (valid p w) (validDecidable p w)
  models p := (WitnessEquiv.refl (Fin p.graph.n → Bool)).restrict _ _ (fun w => by
    letI := validDecidable p w
    change valid p w ↔ decide (valid p w)=true
    exact ⟨fun h => decide_eq_true h,of_decide_eq_true⟩)
  data := (subsetView .cover).data
  samples := cases.map (fun (n,mask,bound) => ⟨Testing.SubsetCases.graph n mask,bound⟩) }

def contradictionCase : threeSatProblem.Instance :=
  ⟨⟨1,[[⟨0,true⟩],[⟨0,false⟩]]⟩,by decide⟩

def duplicateCase : threeSatProblem.Instance :=
  ⟨⟨1,[[⟨0,true⟩,⟨0,true⟩],[⟨0,true⟩,⟨0,true⟩]]⟩,by decide⟩

def oppositeCase : threeSatProblem.Instance :=
  ⟨⟨1,[[⟨0,true⟩,⟨0,false⟩,⟨0,true⟩]]⟩,by decide⟩

def unusedCase : threeSatProblem.Instance :=
  ⟨⟨2,[[⟨0,false⟩]]⟩,by decide⟩

def freeCase : threeSatProblem.Instance :=
  ⟨⟨2,[]⟩,by decide⟩

def embeddedEmptyCase : threeSatProblem.Instance :=
  ⟨⟨1,[[⟨0,true⟩],[]]⟩,by decide⟩

def extraCNF : List threeSatProblem.Instance :=
  [contradictionCase,duplicateCase,oppositeCase,unusedCase,freeCase,embeddedEmptyCase]

def longCase : CNF := ⟨3,[[⟨0,true⟩,⟨1,false⟩,⟨2,true⟩,⟨0,false⟩,⟨1,false⟩]]⟩

def directSAT : View satProblem := ofBoolean
  {NumericRouteProbes.sat with samples :=
    (show List CNF from NumericRouteProbes.sat.samples) ++ extraCNF.map Subtype.val ++ [longCase]}

def directThree : View threeSatProblem := ofBoolean
  {NumericRouteProbes.three with samples := NumericRouteProbes.three.samples ++ extraCNF}

end NPFormal.DominationProbes
