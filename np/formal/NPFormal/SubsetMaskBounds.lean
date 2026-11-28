import NPFormal.SubsetPolarityBounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.SubsetMaskBounds
open SubsetDuality SubsetRows SubsetRowBounds SubsetILPBounds VertexSubsets

def vector (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) : Parameters :=
  let t := card mask
  let q11 := SubsetFieldWidths.inside kind p mask
  let q00 := SubsetFieldWidths.outside kind p mask
  let a := SubsetFieldWidths.closedCoefficientWidth kind p keep t q11 q00
  let b := SubsetFieldWidths.closedRHSWidth kind p keep t q11 q00
  let m := q kind p+active keep
  ⟨p.graph.n,m,2*q kind p+active keep*p.graph.n,a,b,p.graph.n*m*a+m*b,p.graph.n⟩

theorem parameters (kind : Kind) (p : Instance) (keep : Bool) (mask : Fin p.graph.n → Bool) :
    SubsetILPBounds.parameters (SubsetFieldWidths.emitted kind p keep mask)=vector kind p keep mask := by
  let target := SubsetFieldWidths.emitted kind p keep mask
  have dims := BooleanSwitch.dimensions (rowOutput kind p keep) mask
  have rows : target.rows.length=q kind p+active keep := dims.2.1.trans (row_count kind p keep)
  have nz : BinaryILP.nonzeros target=2*q kind p+active keep*p.graph.n :=
    dims.2.2.trans (row_nonzeros kind p keep)
  have a := SubsetFieldWidths.closed_coefficient kind p keep mask
  have b := SubsetFieldWidths.closed_rhs kind p keep mask
  change SubsetILPBounds.parameters target=vector kind p keep mask
  unfold SubsetILPBounds.parameters vector BinaryILP.payload
  rw [rows,nz,a,b]
  rfl

end NPFormal.SubsetMaskBounds
