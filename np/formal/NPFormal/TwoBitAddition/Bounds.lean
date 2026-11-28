import NPFormal.TwoBitAddition.Exclusion
import NPFormal.ModularWords
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TwoBitAddition
open GadgetSubstitution MajorityClosure FiniteCNFSlices FunctionalBlocks

def Relation (w : Fin 6 → Bool) : Prop := wanted (BitCodes.encode 6 w)=true

instance relationDecidable (w : Fin 6 → Bool) : Decidable (Relation w) :=
  inferInstanceAs (Decidable (wanted (BitCodes.encode 6 w)=true))

theorem integer_meaning (w : Fin 6 → Bool) : Relation w ↔
    ((w 0).toNat+2*(w 2).toNat+(w 1).toNat+2*(w 3).toNat)%4=
      (w 4).toNat+2*(w 5).toNat := by
  simp only [Relation,wanted,decide_eq_true_eq]
  have bit (i : Fin 6) := BitCodes.encoded_bit w i
  have b0 : (BitCodes.encode 6 w).testBit 0=w 0 := bit ⟨0,by decide⟩
  have b1 : (BitCodes.encode 6 w).testBit 1=w 1 := bit ⟨1,by decide⟩
  have b2 : (BitCodes.encode 6 w).testBit 2=w 2 := bit ⟨2,by decide⟩
  have b3 : (BitCodes.encode 6 w).testBit 3=w 3 := bit ⟨3,by decide⟩
  have b4 : (BitCodes.encode 6 w).testBit 4=w 4 := bit ⟨4,by decide⟩
  have b5 : (BitCodes.encode 6 w).testBit 5=w 5 := bit ⟨5,by decide⟩
  rw [b0,b1,b2,b3,b4,b5]
  exact ⟨fun h => h.2,fun h => ⟨BitCodes.encode_lt 6 w,h⟩⟩

def Decision {h : Nat} (rows : Formula (Fin (6+h))) : Prop :=
  ∀ w,Relation w ↔ Projected rows (retain 6 h) w

abbrev Valid (h q : Nat) (rows : Formula (Fin (6+h))) : Prop :=
  Counted Relation rows (retain 6 h) q

theorem codec_checked : ∀ u : Fin 128,
    project u.val=BitCodes.encode 6 (MajorityClosure.project (retain 6 1) (TemplateBridge.world 7 u.val)) := by
  decide +kernel

theorem no_one_decision (rows : Formula (Fin 7))
    (width : ∀ row∈rows,row.length≤3) (correct : Decision (h:=1) rows) : False := by
  apply no_one_helper rows width
  exact ProjectedCatalogue.decision_valid Relation rows (retain 6 1) project wanted
    (fun u small => codec_checked ⟨u,small⟩)
    (fun _ accepted => (of_decide_eq_true accepted).1) (fun _ => Iff.rfl) correct

theorem decision_helper_lower {h : Nat} (rows : Formula (Fin (6+h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Decision rows) : 2≤h := by
  cases h with
  | zero =>
    apply False.elim
    apply no_one_decision (CNFFreeBit.rows rows) (CNFFreeBit.width rows width)
    intro source
    have same : CountedFibers.padRetain (retain 6 0)=retain 6 1 := by funext i;rfl
    rw [← same,ProjectedCatalogue.free_projected]
    exact correct source
  | succ h =>
    cases h with
    | zero => exact False.elim (no_one_decision rows width correct)
    | succ h => omega

/-- Includes exact q=1 and every known positive uniform division factor. -/
theorem counted_helper_lower {h q : Nat} (rows : Formula (Fin (6+h)))
    (width : ∀ row∈rows,row.length≤3) (positive : 0<q) (valid : Valid h q rows) : 2≤h :=
  decision_helper_lower rows width (counted_projected Relation rows (retain 6 h) q positive valid)

def inputs : WordCircuits.Inputs 4 := [(⟨0,true⟩,⟨1,true⟩),(⟨2,true⟩,⟨3,true⟩)]

def permutation : WitnessEquiv (Fin 8) (Fin 8) where
  encode i := if i=5 then 6 else if i=6 then 7 else if i=7 then 5 else i
  decode i := if i=5 then 7 else if i=6 then 5 else if i=7 then 6 else i
  decode_encode := by decide +kernel
  encode_decode := by decide +kernel

def construction : Formula (Fin 8) :=
  FiniteCNF.reindex permutation (Program.rows (ModularWords.compile inputs).program)

theorem construction_parameters : construction.length=14 ∧
    (construction.map List.length).sum=40 := ⟨rfl,rfl⟩

theorem construction_width : ∀ row∈construction,row.length≤3 :=
  substitution_width _ _ 3 (Program.width _ 3 (ModularWords.bounded inputs))

theorem uniform_checked : ∀ u : Fin 64,
    CountCubes.count (fun tag : Fin 2 → Bool => evaluate .cnf (split construction)
      (Sum.elim (TemplateBridge.world 6 u.val) tag))=if wanted u.val then 1 else 0 := by
  simp only [Fin.forall_fin_succ]
  repeat' constructor
  all_goals decide +kernel

theorem construction_valid : Valid 2 1 construction := by
  have uniform (w : Fin 6 → Bool) : fiberCount construction (retain 6 2) w=
      if Relation w then 1 else 0 := by
    rw [fiber_count (b:=6) (h:=2)]
    have result := uniform_checked ⟨BitCodes.encode 6 w,BitCodes.encode_lt 6 w⟩
    rw [BitCodes.decode_encode] at result
    cases flag : wanted (BitCodes.encode 6 w) <;> simpa [Relation,flag] using result
  constructor
  · intro w accepted;simpa [accepted] using uniform w
  · intro w rejected;simpa [rejected] using uniform w

theorem construction_minimum_helpers {h : Nat} (rows : Formula (Fin (6+h)))
    (width : ∀ row∈rows,row.length≤3) (correct : Decision rows) : 8≤6+h := by
  have bound := decision_helper_lower rows width correct
  omega

def strictConstruction : Formula (Fin 9) := CNFFreeBit.rows construction

theorem strict_valid : Valid 3 2 strictConstruction := by
  have same : CountedFibers.padRetain (retain 6 2)=retain 6 3 := by funext i;rfl
  rw [Valid,strictConstruction,← same]
  exact CountedFibers.padded_counted Relation construction (retain 6 2) 1 construction_valid

theorem strict_parameters : strictConstruction.length=14 ∧
    (strictConstruction.map List.length).sum=40 := by
  have sizes := CNFFreeBit.parameters construction
  unfold strictConstruction
  rw [sizes.1,sizes.2]
  exact construction_parameters

def ordinaryWitnesses : WitnessEquiv (Fin 4 → Bool)
    (Solutions satProblem (FiniteCNF.formula 8 construction)) :=
  ((Program.witnesses (ModularWords.compile inputs).program).trans
    (FiniteCNF.reindexWitnesses permutation _)).trans (FiniteCNF.formulaWitnesses 8 construction)

def strictWitnesses : WitnessEquiv ((Fin 4 → Bool) × Bool)
    (Solutions satProblem (OrdinaryPadding.output (FiniteCNF.formula 8 construction))) :=
  OrdinaryPadding.witnesses ordinaryWitnesses

theorem ordinary_count : EncodingBounds.modelCount 8
    (PalomarBridge.formula (FiniteCNF.formula 8 construction))=16 := by
  have counted := OrdinaryCNF.count_of_equiv _ ordinaryWitnesses (CanonicalColumns.columns 4)
  simpa only [CanonicalColumns.columns_length,(FiniteCNF.formula_parameters 8 construction).1] using counted

theorem strict_count : EncodingBounds.modelCount
    (OrdinaryPadding.output (FiniteCNF.formula 8 construction)).n
    (PalomarBridge.formula (OrdinaryPadding.output (FiniteCNF.formula 8 construction)))=32 := by
  have counted := OrdinaryPadding.count_factor (FiniteCNF.formula 8 construction)
  rw [(FiniteCNF.formula_parameters 8 construction).1,ordinary_count] at counted
  exact counted

end NPFormal.TwoBitAddition
