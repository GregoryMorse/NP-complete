import NPFormal.NumericILP
import NPFormal.ProjectedILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ILPFreeBit
open BinaryILP

def liftRow {n : Nat} (r : Row n) : Row (n+1) := ⟨Fin.lastCases 0 r.coefficient,r.rhs⟩

def output (p : Instance) : Instance where
  n := p.n+1
  rows := p.rows.map liftRow
  coefficientBits := p.coefficientBits
  rhsBits := p.rhsBits
  coefficientPositive := p.coefficientPositive
  rhsPositive := p.rhsPositive
  coefficientsFit r member i := by
    obtain ⟨original,originalMember,equal⟩ := List.mem_map.mp member
    subst r
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [liftRow,Fin.lastCases_last] using
        SignedWidths.fits_mono 0 1 p.coefficientBits (by have := p.coefficientPositive;omega) (by decide)
    · simpa only [liftRow,Fin.lastCases_castSucc] using p.coefficientsFit original originalMember j
  rhsFit r member := by
    obtain ⟨original,originalMember,equal⟩ := List.mem_map.mp member
    subst r
    exact p.rhsFit original originalMember

theorem semantics (p : Instance) (w : Fin p.n → Bool) (tag : Bool) :
    accepts (output p) (Fin.lastCases tag w) ↔ accepts p w := by
  have rowValue (r : Row p.n) : (liftRow r).lhs (Fin.lastCases tag w)=r.lhs w := by
    simp [Row.lhs,liftRow,ProjectedILP.dot_last]
  have agree (r : Row p.n) : decide ((liftRow r).lhs (Fin.lastCases tag w)≤(liftRow r).rhs)=
      decide (r.lhs w≤r.rhs) := by
    rw [rowValue]
    rfl
  change ((p.rows.map liftRow).all (fun r => decide (r.lhs (Fin.lastCases tag w)≤r.rhs)))=true ↔
    p.rows.all (fun r => decide (r.lhs w≤r.rhs))=true
  simp only [List.all_map,Function.comp_def,agree]

def sourceCodec (p : Instance) :
    WitnessEquiv ((Solutions problem p) × Bool)
      {pair : Bool × (Fin p.n → Bool) // accepts p pair.2} where
  encode source := ⟨(source.2,source.1.val),source.1.property⟩
  decode target := (⟨target.val.2,target.property⟩,target.val.1)
  decode_encode _ := rfl
  encode_decode _ := rfl

def witnesses (p : Instance) :
    WitnessEquiv ((Solutions problem p) × Bool) (Solutions problem (output p)) :=
  (sourceCodec p).trans ((CanonicalColumns.appendBit p.n).restrict _ _ (fun source => by
    simpa only [problem,CanonicalColumns.appendBit] using (semantics p source.2 source.1).symm))

theorem encode_value (p : Instance) (w : Solutions problem p) (tag : Bool) :
    ((witnesses p).encode (w,tag)).val=Fin.lastCases tag w.val := rfl

theorem count_factor (p : Instance) : ILPCountBounds.models (output p)=ILPCountBounds.models p*2 := by
  have counted := NumericILP.count_of_equiv (output p) (witnesses p)
    ((ILPCountBounds.modelEnumeration p).product BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,ILPCountBounds.modelEnumeration_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] using counted

theorem count_division (p : Instance) : ILPCountBounds.models (output p)/2=ILPCountBounds.models p := by
  rw [count_factor]
  omega

theorem row_nonzeros {n : Nat} (r : Row n) : BinaryILP.rowNonzeros (liftRow r)=BinaryILP.rowNonzeros r := by
  simp [BinaryILP.rowNonzeros,liftRow,List.finRange_succ_last,List.filter_map,
    List.filter_append,List.filter_cons,List.filter_nil,Function.comp_def]

theorem parameters (p : Instance) : (output p).n=p.n+1 ∧
    (output p).rows.length=p.rows.length ∧ BinaryILP.nonzeros (output p)=BinaryILP.nonzeros p ∧
    (output p).coefficientBits=p.coefficientBits ∧ (output p).rhsBits=p.rhsBits := by
  simp [output,BinaryILP.nonzeros,List.map_map,Function.comp_def,row_nonzeros]

theorem payload (p : Instance) :
    BinaryILP.payload (output p)=BinaryILP.payload p+p.rows.length*p.coefficientBits := by
  simp only [BinaryILP.payload,(parameters p).1,(parameters p).2.1,
    (parameters p).2.2.2.1,(parameters p).2.2.2.2]
  rw [Nat.add_mul,Nat.one_mul,Nat.add_mul]
  omega

end NPFormal.ILPFreeBit
