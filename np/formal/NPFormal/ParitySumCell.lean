import NPFormal.ParityCostBounds
import NPFormal.FiniteCNFSlices
import NPFormal.OrdinaryPadding
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ParitySumCell
open GadgetSubstitution ParityRelations ParitySlices CNFSlices

def xorRows {V : Type} (a b out : Signed V) : Formula V :=
  [[a,b,out.neg],[a.neg,b.neg,out.neg],[a,b.neg,out],[a.neg,b,out]]

theorem xor_truth {V : Type} (a b out : Signed V) (w : V → Bool) :
    evaluate .cnf (xorRows a b out) w=true ↔ out.eval w=Bool.xor (a.eval w) (b.eval w) := by
  cases av : a.eval w <;> cases bv : b.eval w <;> cases sv : out.eval w <;>
    simp [xorRows,evaluate,rowTruth,eval_neg,av,bv,sv]

def port (i : Fin 4) : Signed (Sum (Fin 4) (Fin 1)) := ⟨.inl i,true⟩
def auxiliary : Signed (Sum (Fin 4) (Fin 1)) := ⟨.inr 0,true⟩

def construction : Formula (Sum (Fin 4) (Fin 1)) :=
  xorRows (port 0) (port 1) auxiliary ++ xorRows auxiliary (port 2) (port 3)

def strictConstruction : Formula (Sum (Fin 4) (Fin 2)) := pad construction

theorem semantics (w : Fin 4 → Bool) (tag : Fin 1 → Bool) :
    evaluate .cnf construction (Sum.elim w tag)=true ↔ Even w ∧ tag 0=Bool.xor (w 0) (w 1) := by
  have split : evaluate .cnf construction (Sum.elim w tag)=
      (evaluate .cnf (xorRows (port 0) (port 1) auxiliary) (Sum.elim w tag) &&
        evaluate .cnf (xorRows auxiliary (port 2) (port 3)) (Sum.elim w tag)) := by
    simp only [construction,evaluate,List.all_append]
  rw [split,Bool.and_eq_true_iff,xor_truth,xor_truth]
  change (tag 0=Bool.xor (w 0) (w 1) ∧ w 3=Bool.xor (tag 0) (w 2)) ↔ _
  constructor
  · rintro ⟨first,last⟩;exact ⟨by simpa [Even,first] using last,first⟩
  · rintro ⟨even,first⟩;exact ⟨first,by simpa [Even,first] using even⟩

theorem uniform_checked : ∀ u : Fin 16,
    completions construction (TemplateBridge.world 4 u.val)=
      if Even (TemplateBridge.world 4 u.val) then 1 else 0 := by decide +kernel

theorem uniform : Uniform construction 1 := by
  intro w
  have result := uniform_checked ⟨BitCodes.encode 4 w,BitCodes.encode_lt 4 w⟩
  simpa only [BitCodes.decode_encode] using result

theorem strict_uniform : Uniform strictConstruction 2 := by
  intro w
  change CountCubes.count (fun tag : Fin 2 → Bool => evaluate .cnf (pad construction) (Sum.elim w tag))=_
  rw [CountCubes.count_split]
  simp only [pad_truth]
  change completions construction w+completions construction w=_
  rw [uniform w]
  by_cases even : Even w <;> simp [even]

theorem width : ∀ row∈construction,row.length≤3 := by
  simp [construction,xorRows]

theorem parameters : construction.length=8 ∧ (construction.map List.length).sum=24 := ⟨rfl,rfl⟩

def boundaryWitnesses : WitnessEquiv (Fin 3 → Bool) {w : Fin 4 → Bool // Even w} where
  encode w := ⟨Fin.lastCases (Bool.xor (Bool.xor (w 0) (w 1)) (w 2)) w,by rfl⟩
  decode w := fun i => w.val i.castSucc
  decode_encode _ := by funext i;simp
  encode_decode w := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · exact w.property.symm
    · simp

def pairWitnesses : WitnessEquiv {w : Fin 4 → Bool // Even w}
    {pair : (Fin 4 → Bool) × (Fin 1 → Bool) // evaluate .cnf construction (Sum.elim pair.1 pair.2)=true} where
  encode w := ⟨(w.val,fun _ => Bool.xor (w.val 0) (w.val 1)),
    (semantics w.val (fun _ => Bool.xor (w.val 0) (w.val 1))).mpr ⟨w.property,rfl⟩⟩
  decode pair := ⟨pair.val.1,((semantics pair.val.1 pair.val.2).mp pair.property).1⟩
  decode_encode _ := rfl
  encode_decode pair := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · funext i
      have same := ((semantics pair.val.1 pair.val.2).mp pair.property).2
      have only : i=(0 : Fin 1) := Fin.ext (by omega)
      subst i
      exact same.symm

def output : CNF := FiniteCNF.formula 5 (FiniteCNFSlices.flatten construction)
def strictOutput : CNF := OrdinaryPadding.output output

def ordinaryWitnesses : WitnessEquiv (Fin 3 → Bool) (Solutions satProblem output) :=
  boundaryWitnesses.trans (pairWitnesses.trans (FiniteCNFSlices.ordinaryWitnesses construction))

def strictWitnesses : WitnessEquiv ((Fin 3 → Bool) × Bool) (Solutions satProblem strictOutput) :=
  OrdinaryPadding.witnesses ordinaryWitnesses

theorem exact_count : EncodingBounds.modelCount 5 (PalomarBridge.formula output)=8 := by
  exact (FiniteCNFSlices.ordinary_count construction).trans (total_uniform construction 1 uniform)

theorem strict_count : EncodingBounds.modelCount 6 (PalomarBridge.formula strictOutput)=16 := by
  have counted := OrdinaryCNF.count_of_equiv strictOutput strictWitnesses
    ((CanonicalColumns.columns 3).product BooleanGadgets.boolEnumeration)
  change EncodingBounds.modelCount 6 (PalomarBridge.formula strictOutput)=_ at counted
  simpa [Enumeration.product_length,CanonicalColumns.columns_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] using counted

theorem strict_output : strictOutput=FiniteCNF.formula 6 (FiniteCNFSlices.flatten strictConstruction) := by rfl

theorem output_parameters : output.n=5 ∧ output.clauses.length=8 ∧
    (output.clauses.map List.length).sum=24 := ⟨rfl,rfl,rfl⟩

theorem strict_parameters : strictOutput.n=6 ∧ strictOutput.clauses.length=8 ∧
    (strictOutput.clauses.map List.length).sum=24 := ⟨rfl,rfl,rfl⟩

/-- Decision-correct control with two completions when a=0 and one when a=1. -/
def nonuniform : Formula (Sum (Fin 4) (Fin 2)) :=
  strictConstruction++[[⟨.inl 0,false⟩,⟨.inr 1,true⟩]]

theorem nonuniform_checked : ∀ u : Fin 16,completions nonuniform (TemplateBridge.world 4 u.val)=
    if Even (TemplateBridge.world 4 u.val) then (if u.val.testBit 0 then 1 else 2) else 0 := by
  decide +kernel

theorem no_uniform_factor (q : Nat) : ¬Uniform nonuniform q := by
  intro valid
  have first := valid (TemplateBridge.world 4 0)
  have second := valid (TemplateBridge.world 4 15)
  have zero := nonuniform_checked (0 : Fin 16)
  have last := nonuniform_checked (15 : Fin 16)
  have evenZero : Even (TemplateBridge.world 4 0) := by decide
  have evenLast : Even (TemplateBridge.world 4 15) := by decide
  simp only [evenZero,evenLast,ite_true] at first second
  change completions nonuniform (TemplateBridge.world 4 0)=2 at zero
  change completions nonuniform (TemplateBridge.world 4 15)=1 at last
  omega

end NPFormal.ParitySumCell
