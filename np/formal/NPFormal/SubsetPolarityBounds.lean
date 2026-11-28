import NPFormal.SubsetPolarity
import NPFormal.SubsetFieldWidths
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.SubsetPolarityBounds
open SubsetDuality SubsetRows SubsetKernels SubsetPolarity SubsetRowBounds SubsetILPBounds

def rowVector (kind : Kind) (p : Instance) (encoding : Encoding) : Parameters :=
  let keep := keepCard kind p
  let mask := rowMask kind p encoding
  let t := min (prefixSize kind p encoding) p.graph.n
  let q11 := SubsetFieldWidths.inside kind p mask
  let q00 := SubsetFieldWidths.outside kind p mask
  let a := SubsetFieldWidths.closedCoefficientWidth kind p keep t q11 q00
  let b := SubsetFieldWidths.closedRHSWidth kind p keep t q11 q00
  let m := q kind p+active keep
  ⟨p.graph.n,m,2*q kind p+active keep*p.graph.n,a,b,p.graph.n*m*a+m*b,p.graph.n⟩

def expected (kind : Kind) (p : Instance) (encoding : Encoding) : Parameters :=
  if impossible kind p then ⟨0,1,0,1,1,1,0⟩ else
  if extreme kind p then
    if (conflicts kind p).length=0 then ⟨0,0,0,1,1,0,0⟩ else ⟨0,1,0,1,1,1,0⟩
  else rowVector kind p encoding

theorem row_parameters (kind : Kind) (p : Instance) (encoding : Encoding) :
    parameters (SubsetFieldWidths.emitted kind p (keepCard kind p) (rowMask kind p encoding))=
      rowVector kind p encoding := by
  let target := SubsetFieldWidths.emitted kind p (keepCard kind p) (rowMask kind p encoding)
  have dims := BooleanSwitch.dimensions (rowOutput kind p (keepCard kind p)) (rowMask kind p encoding)
  have rows : target.rows.length=q kind p+active (keepCard kind p) :=
    dims.2.1.trans (row_count kind p (keepCard kind p))
  have nz : BinaryILP.nonzeros target=2*q kind p+active (keepCard kind p)*p.graph.n :=
    dims.2.2.trans (row_nonzeros kind p (keepCard kind p))
  have a := SubsetFieldWidths.closed_coefficient kind p (keepCard kind p) (rowMask kind p encoding)
  have b := SubsetFieldWidths.closed_rhs kind p (keepCard kind p) (rowMask kind p encoding)
  change parameters target=rowVector kind p encoding
  unfold parameters rowVector BinaryILP.payload
  rw [rows,nz,a,b,rowMask_card]
  rfl

theorem output_parameters (kind : Kind) (p : Instance) (encoding : Encoding) :
    parameters (SubsetPolarity.output kind p encoding)=expected kind p encoding := by
  unfold SubsetPolarity.output base SubsetILP.output expected
  simp only [Bool.true_eq,ite_true]
  split
  · change parameters (BooleanSwitch.prefixOutput BinaryILP.falseInstance _)=_
    simp only [BinaryILP.falseInstance,BinaryILP.trueInstance,BooleanSwitch.prefix_empty]
    exact SubsetILPBounds.false_parameters
  · split
    · split
      · change parameters (BooleanSwitch.prefixOutput BinaryILP.trueInstance _)=_
        simp only [BinaryILP.falseInstance,BinaryILP.trueInstance,BooleanSwitch.prefix_empty]
        exact SubsetILPBounds.true_parameters
      · change parameters (BooleanSwitch.prefixOutput BinaryILP.falseInstance _)=_
        simp only [BinaryILP.falseInstance,BinaryILP.trueInstance,BooleanSwitch.prefix_empty]
        exact SubsetILPBounds.false_parameters
    · exact row_parameters kind p encoding

end NPFormal.SubsetPolarityBounds
