import NPFormal.CountedFibers
import NPFormal.BooleanCells
import NPFormal.HalfAdderCell
import NPFormal.FullAdderCell
import NPFormal.ClauseCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CellWidths
open GadgetSubstitution MajorityClosure

inductive Kind where
  | half | full | conj | disj | xor
  deriving DecidableEq, BEq, Repr

def boundary : Kind → Nat
  | .half => 4 | .full => 5 | _ => 3

def dimension : Kind → Nat
  | .half => 4 | .full => 6 | _ => 3

def relation : (kind : Kind) → (Fin (boundary kind) → Bool) → Prop
  | .half => MajorityClosure.halfAdder | .full => MajorityClosure.fullAdder
  | .conj => MajorityClosure.andGate | .disj => MajorityClosure.orGate | .xor => MajorityClosure.xorGate

def a : Signed (Fin 2) := ⟨0,true⟩
def b : Signed (Fin 2) := ⟨1,true⟩

def rows : (kind : Kind) → Formula (Fin (dimension kind))
  | .half => HalfAdderCell.rows a b
  | .full => FullAdderCell.rows ⟨0,true⟩ ⟨1,true⟩ ⟨2,true⟩
  | .conj => BooleanCells.andRows a b
  | .disj => BooleanCells.orRows a b
  | .xor => BooleanCells.xorRows a b

def fullRetain : Fin 5 → Fin 6 :=
  Fin.cases 0 (Fin.cases 1 (Fin.cases 2 (Fin.cases 4 (fun _ => 5))))

def retain : (kind : Kind) → Fin (boundary kind) → Fin (dimension kind)
  | .full => fullRetain | .half => id | .conj => id | .disj => id | .xor => id

def fullComplete (source : Fin 5 → Bool) : Fin 6 → Bool :=
  Fin.cases (source 0) (Fin.cases (source 1) (Fin.cases (source 2)
    (Fin.cases (source 1 != source 2) (Fin.cases (source 3) (fun _ => source 4)))))

@[simp] theorem fullRetain_zero : fullRetain 0=0 := rfl
@[simp] theorem fullRetain_one : fullRetain 1=1 := rfl
@[simp] theorem fullRetain_two : fullRetain 2=2 := rfl
@[simp] theorem fullRetain_three : fullRetain 3=4 := rfl
@[simp] theorem fullRetain_four : fullRetain 4=5 := rfl

@[simp] theorem fullComplete_zero (source : Fin 5 → Bool) : fullComplete source 0=source 0 := rfl
@[simp] theorem fullComplete_one (source : Fin 5 → Bool) : fullComplete source 1=source 1 := rfl
@[simp] theorem fullComplete_two (source : Fin 5 → Bool) : fullComplete source 2=source 2 := rfl
@[simp] theorem fullComplete_three (source : Fin 5 → Bool) : fullComplete source 3=(source 1 != source 2) := rfl
@[simp] theorem fullComplete_four (source : Fin 5 → Bool) : fullComplete source 4=source 3 := rfl
@[simp] theorem fullComplete_five (source : Fin 5 → Bool) : fullComplete source 5=source 4 := rfl

def complete : (kind : Kind) → (Fin (boundary kind) → Bool) → (Fin (dimension kind) → Bool)
  | .full => fullComplete | .half => id | .conj => id | .disj => id | .xor => id

theorem retained (kind : Kind) (source : Fin (boundary kind) → Bool) :
    project (retain kind) (complete kind source)=source := by
  cases kind with
  | half => rfl
  | conj => rfl
  | disj => rfl
  | xor => rfl
  | full =>
    change Fin 5 → Bool at source
    change project fullRetain (fullComplete source)=source
    apply (CountedFibers.assignment_eq_iff _ _).mpr
    simp [BitCodes.encode,project] <;> rfl

theorem pointwise (kind : Kind) (target : Fin (dimension kind) → Bool) :
    evaluate .cnf (rows kind) target=true ↔
      relation kind (project (retain kind) target) ∧ target=complete kind (project (retain kind) target) := by
  rw [CountedFibers.assignment_eq_iff]
  cases kind with
  | half =>
    change Fin 4 → Bool at target
    cases h0 : target 0 <;> cases h1 : target 1 <;> cases h2 : target 2 <;> cases h3 : target 3 <;>
      simp [rows,HalfAdderCell.rows,FunctionalBlocks.signedInput,FunctionalBlocks.helper,
        evaluate,rowTruth,Signed.eval,Signed.neg,dimension,boundary,a,b,relation,MajorityClosure.halfAdder,project,retain,complete,BitCodes.encode,h0,h1,h2,h3]
  | full =>
    change Fin 6 → Bool at target
    cases h0 : target 0 <;> cases h1 : target 1 <;> cases h2 : target 2 <;>
      cases h3 : target 3 <;> cases h4 : target 4 <;> cases h5 : target 5 <;>
      simp [rows,FullAdderCell.rows,FullAdderCell.input,FullAdderCell.helper,evaluate,rowTruth,Signed.eval,Signed.neg,dimension,boundary,
        relation,MajorityClosure.fullAdder,project,retain,complete,BitCodes.encode,h0,h1,h2,h3,h4,h5]
  | conj =>
    change Fin 3 → Bool at target
    cases h0 : target 0 <;> cases h1 : target 1 <;> cases h2 : target 2 <;>
      simp [rows,BooleanCells.andRows,FunctionalBlocks.signedInput,FunctionalBlocks.helper,
        evaluate,rowTruth,Signed.eval,Signed.neg,dimension,boundary,a,b,relation,MajorityClosure.andGate,project,retain,complete,BitCodes.encode,h0,h1,h2]
  | disj =>
    change Fin 3 → Bool at target
    cases h0 : target 0 <;> cases h1 : target 1 <;> cases h2 : target 2 <;>
      simp [rows,BooleanCells.orRows,FunctionalBlocks.signedInput,FunctionalBlocks.helper,
        evaluate,rowTruth,Signed.eval,Signed.neg,dimension,boundary,a,b,relation,MajorityClosure.orGate,project,retain,complete,BitCodes.encode,h0,h1,h2]
  | xor =>
    change Fin 3 → Bool at target
    cases h0 : target 0 <;> cases h1 : target 1 <;> cases h2 : target 2 <;>
      simp [rows,BooleanCells.xorRows,FunctionalBlocks.signedInput,FunctionalBlocks.helper,
        evaluate,rowTruth,Signed.eval,Signed.neg,dimension,boundary,a,b,relation,MajorityClosure.xorGate,project,retain,complete,BitCodes.encode,h0,h1,h2]

theorem exact (kind : Kind) : Counted (relation kind) (rows kind) (retain kind) 1 := by
  apply CountedFibers.counted_unique (relation kind) (rows kind) (retain kind) (complete kind)
  · intro target truth;exact ((pointwise kind target).mp truth).1
  · intro source valid
    apply (pointwise kind _).mpr
    rw [retained]
    exact ⟨valid,rfl⟩
  · intro source _;exact retained kind source
  · intro target truth;exact ((pointwise kind target).mp truth).2

def rawWitnesses (kind : Kind) :
    WitnessEquiv {source : Fin (boundary kind) → Bool // relation kind source}
      {target : Fin (dimension kind) → Bool // evaluate .cnf (rows kind) target=true} where
  encode source := ⟨complete kind source.val,by
    apply (pointwise kind _).mpr
    rw [retained]
    exact ⟨source.property,rfl⟩⟩
  decode target := ⟨project (retain kind) target.val,((pointwise kind target.val).mp target.property).1⟩
  decode_encode source := Subtype.ext (retained kind source.val)
  encode_decode target := Subtype.ext (((pointwise kind target.val).mp target.property).2.symm)

def ordinaryWitnesses (kind : Kind) :
    WitnessEquiv {source : Fin (boundary kind) → Bool // relation kind source}
      (Solutions satProblem (FiniteCNF.formula (dimension kind) (rows kind))) :=
  (rawWitnesses kind).trans (FiniteCNF.formulaWitnesses _ _)

def strictWitnesses (kind : Kind) :
    WitnessEquiv ({source : Fin (boundary kind) → Bool // relation kind source} × Bool)
      (Solutions satProblem (FiniteCNF.formula (dimension kind+1) (CNFFreeBit.rows (rows kind)))) :=
  FunctionalBlocks.taggedWitnesses (rows kind) (rawWitnesses kind)

theorem strict (kind : Kind) :
    Counted (relation kind) (CNFFreeBit.rows (rows kind)) (CountedFibers.padRetain (retain kind)) 2 :=
  CountedFibers.padded_counted (relation kind) (rows kind) (retain kind) 1 (exact kind)

theorem not_closed (kind : Kind) : ¬ Closed (relation kind) := by
  cases kind
  · exact halfAdder_not_closed
  · exact fullAdder_not_closed
  · exact andGate_not_closed
  · exact orGate_not_closed
  · exact xorGate_not_closed

/-- Every coordinate-projected representation, with any number of helpers. -/
theorem decision_width_lower {W : Type} (kind : Kind) (formula : Formula W)
    (ports : Fin (boundary kind) → W)
    (correct : ∀ source, relation kind source ↔ Projected formula ports source) :
    ∃ row ∈ formula,3≤row.length := width_lower (relation kind) (not_closed kind) formula ports correct

theorem counted_width_lower {n : Nat} (kind : Kind) (formula : Formula (Fin n))
    (ports : Fin (boundary kind) → Fin n) (q : Nat) (positive : 0<q)
    (counted : Counted (relation kind) formula ports q) :
    ∃ row ∈ formula,3≤row.length :=
  MajorityClosure.counted_width_lower (relation kind) (not_closed kind) formula ports q positive counted

theorem minimum_width {W : Type} (kind : Kind) (formula : Formula W)
    (ports : Fin (boundary kind) → W)
    (correct : ∀ source, relation kind source ↔ Projected formula ports source) :
    3≤ClauseCosts.width formula := by
  obtain ⟨row,member,large⟩ := decision_width_lower kind formula ports correct
  exact Nat.le_trans large ((ClauseCosts.width_le formula _).mp (Nat.le_refl _) row member)

theorem counted_minimum_width {n : Nat} (kind : Kind) (formula : Formula (Fin n))
    (ports : Fin (boundary kind) → Fin n) (q : Nat) (positive : 0<q)
    (counted : Counted (relation kind) formula ports q) :
    3≤ClauseCosts.width formula := minimum_width kind formula ports
      (counted_projected (relation kind) formula ports q positive counted)

theorem width (kind : Kind) : ClauseCosts.width (rows kind)=3 := by
  cases kind <;> rfl

theorem strict_width (kind : Kind) : ClauseCosts.width (CNFFreeBit.rows (rows kind))=3 := by
  rw [CNFFreeBit.rows,ClauseCosts.width_substitute,width]

end NPFormal.CellWidths
