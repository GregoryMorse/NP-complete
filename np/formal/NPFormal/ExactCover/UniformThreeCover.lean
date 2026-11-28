import NPFormal.ExactCover.SparseCover
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.UniformThreeCover

/-- The distinct-row X3C input convention. Increasing row entries make list
    equality coincide with equality of the represented three-element sets. -/
structure Instance where
  cover : SparseCover.Instance
  balanced : 3 ∣ cover.elements
  uniform : ∀ row ∈ cover.rows,row.length=3
  ordered : ∀ row ∈ cover.rows,row.Pairwise (fun a b => a.val<b.val)
  distinct : cover.rows.Nodup

def problem : Problem where
  Instance := Instance
  Witness p := SparseCover.problem.Witness p.cover
  valid p := SparseCover.problem.valid p.cover

def exactCover : ParsimoniousReduction problem SparseCover.problem :=
  ⟨Instance.cover,fun _ => WitnessEquiv.refl _⟩

def sat (mode : ExactCoverCNF.Mode) : ParsimoniousReduction problem satProblem :=
  exactCover.trans (SparseCover.sat mode)

def three (mode : ExactCoverCNF.Mode) : ParsimoniousReduction problem NumericRoutes.threeSatProblem :=
  exactCover.trans (SparseCover.three mode)

end NPFormal.UniformThreeCover
