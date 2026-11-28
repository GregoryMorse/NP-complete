import NPFormal.SubsetILP
import NPFormal.SubsetRowBounds
import NPFormal.ILPCosts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetILPBounds
open SubsetDuality SubsetRows SubsetRowBounds SubsetKernels

structure Parameters where
  variables : Nat
  rows : Nat
  nonzeros : Nat
  coefficientBits : Nat
  rhsBits : Nat
  payload : Nat
  witnessBits : Nat

def parameters (p : BinaryILP.Instance) : Parameters :=
  ⟨p.n,p.rows.length,BinaryILP.nonzeros p,p.coefficientBits,p.rhsBits,BinaryILP.payload p,p.n⟩

def rowParameters (kind : Kind) (p : Instance) (keep : Bool) : Parameters :=
  let m := q kind p+active keep
  ⟨p.graph.n,m,2*q kind p+active keep*p.graph.n,coefficientWidth kind p keep,rhsWidth kind p keep,
    p.graph.n*m*coefficientWidth kind p keep+m*rhsWidth kind p keep,p.graph.n⟩

def expected (kind : Kind) (p : Instance) (compact : Bool) : Parameters :=
  if compact then
    if impossible kind p then ⟨0,1,0,1,1,1,0⟩ else
    if extreme kind p then
      if (conflicts kind p).length=0 then ⟨0,0,0,1,1,0,0⟩ else ⟨0,1,0,1,1,1,0⟩
    else rowParameters kind p (keepCard kind p)
  else rowParameters kind p true

theorem row_parameters (kind : Kind) (p : Instance) (keep : Bool) :
    parameters (rowOutput kind p keep)=rowParameters kind p keep := by
  unfold parameters rowParameters
  rw [row_count,row_nonzeros,coefficient_bits,rhs_bits,payload_formula]
  rfl

theorem true_parameters : parameters BinaryILP.trueInstance=⟨0,0,0,1,1,0,0⟩ := by
  have facts := BinaryILP.true_parameters
  unfold parameters
  congr <;> omega

theorem false_parameters : parameters BinaryILP.falseInstance=⟨0,1,0,1,1,1,0⟩ := by
  have facts := BinaryILP.false_parameters
  unfold parameters
  congr <;> omega

theorem output_parameters (kind : Kind) (p : Instance) (compact : Bool) :
    parameters (SubsetILP.output kind p compact)=expected kind p compact := by
  unfold SubsetILP.output expected
  split
  · split
    · exact false_parameters
    · split
      · split
        · exact true_parameters
        · exact false_parameters
      · exact row_parameters kind p (keepCard kind p)
  · exact row_parameters kind p true

theorem row_sublist (kind : Kind) (p : Instance) (keep : Bool) :
    (rows kind p keep).Sublist (rows kind p true) := by
  cases keep
  · simp [rows]
  · exact List.Sublist.refl _

theorem row_dominance (kind : Kind) (p : Instance) (keep : Bool) :
    ILPCosts.Below (rowOutput kind p keep) (rowOutput kind p true) :=
  ILPCosts.pack_sublist p.graph.n _ _ (row_sublist kind p keep)

theorem compact_dominance (kind : Kind) (p : Instance) :
    ILPCosts.Below (SubsetILP.output kind p true) (SubsetILP.output kind p false) := by
  change ILPCosts.Below (if impossible kind p then BinaryILP.falseInstance else
    if extreme kind p then if (conflicts kind p).length=0 then BinaryILP.trueInstance else BinaryILP.falseInstance
    else rowOutput kind p (keepCard kind p)) (rowOutput kind p true)
  split
  · next bad =>
    apply ILPCosts.false_minimum
    intro w accepted
    exact impossible_empty kind p bad w ((raw_semantics kind p w).mpr accepted)
  · split
    · next boundary =>
      split
      · exact ILPCosts.true_minimum _
      · next nonzero =>
        apply ILPCosts.false_minimum
        intro w accepted
        exact extreme_empty kind p boundary nonzero w ((raw_semantics kind p w).mpr accepted)
    · exact row_dominance kind p (keepCard kind p)

end NPFormal.SubsetILPBounds
