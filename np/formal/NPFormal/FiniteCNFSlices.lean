import NPFormal.CNFSlices
import NPFormal.PrivateLayout
import NPFormal.FiniteCNF
import NPFormal.OrdinaryCNF
import NPFormal.FiniteModels
import NPFormal.FiniteRegions
import NPFormal.CountedFibers
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.FiniteCNFSlices
open GadgetSubstitution

def splitVar (b h : Nat) : Fin (b+h) → Sum (Fin b) (Fin h) :=
  Fin.addCases Sum.inl Sum.inr

def flatVar (b h : Nat) : Sum (Fin b) (Fin h) → Fin (b+h) :=
  Sum.elim (Fin.castAdd h) (Fin.natAdd b)

def variables (b h : Nat) : WitnessEquiv (Sum (Fin b) (Fin h)) (Fin (b+h)) where
  encode := flatVar b h
  decode := splitVar b h
  decode_encode v := by cases v <;> simp [flatVar,splitVar]
  encode_decode v := by refine Fin.addCases (fun i => ?_) (fun i => ?_) v <;> simp [flatVar,splitVar]

def split {b h : Nat} (rows : Formula (Fin (b+h))) : Formula (Sum (Fin b) (Fin h)) :=
  substitute (fun i => ⟨splitVar b h i,true⟩) rows

def flatten {b h : Nat} (rows : Formula (Sum (Fin b) (Fin h))) : Formula (Fin (b+h)) :=
  substitute (fun i => ⟨flatVar b h i,true⟩) rows

theorem split_truth {b h : Nat} (rows : Formula (Fin (b+h))) (w : Fin b → Bool) (tag : Fin h → Bool) :
    evaluate .cnf (split rows) (Sum.elim w tag)=evaluate .cnf rows (Fin.addCases w tag) := by
  rw [split,evaluate_substitute]
  congr 1
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp [pullback,Signed.eval,splitVar]

theorem flatten_truth {b h : Nat} (rows : Formula (Sum (Fin b) (Fin h)))
    (w : Fin b → Bool) (tag : Fin h → Bool) :
    evaluate .cnf (flatten rows) (Fin.addCases w tag)=evaluate .cnf rows (Sum.elim w tag) := by
  rw [flatten,evaluate_substitute]
  congr 1
  funext i
  cases i <;> simp [pullback,Signed.eval,flatVar]

theorem split_parameters {b h : Nat} (rows : Formula (Fin (b+h))) :
    (split rows).length=rows.length ∧ (split rows).map List.length=rows.map List.length :=
  substitution_sizes _ rows

theorem flatten_parameters {b h : Nat} (rows : Formula (Sum (Fin b) (Fin h))) :
    (flatten rows).length=rows.length ∧ (flatten rows).map List.length=rows.map List.length :=
  substitution_sizes _ rows

def rawWitnesses {b h : Nat} (rows : Formula (Sum (Fin b) (Fin h))) :
    WitnessEquiv {pair : (Fin b → Bool) × (Fin h → Bool) // evaluate .cnf rows (Sum.elim pair.1 pair.2)=true}
      {w : Fin (b+h) → Bool // evaluate .cnf (flatten rows) w=true} :=
  (PrivateLayout.join b h Bool).restrict _ _ (fun pair => by
    change evaluate .cnf rows (Sum.elim pair.1 pair.2)=true ↔
      evaluate .cnf (flatten rows) (Fin.addCases pair.1 pair.2)=true
    rw [flatten_truth])

def ordinaryWitnesses {b h : Nat} (rows : Formula (Sum (Fin b) (Fin h))) :
    WitnessEquiv {pair : (Fin b → Bool) × (Fin h → Bool) // evaluate .cnf rows (Sum.elim pair.1 pair.2)=true}
      (Solutions satProblem (FiniteCNF.formula (b+h) (flatten rows))) :=
  (rawWitnesses rows).trans (FiniteCNF.formulaWitnesses _ _)

theorem ordinary_count {b h : Nat} (rows : Formula (Sum (Fin b) (Fin h))) :
    EncodingBounds.modelCount (b+h) (PalomarBridge.formula (FiniteCNF.formula (b+h) (flatten rows)))=
      FiniteRegions.mass (CanonicalColumns.columns b).values
        (fun w => CountCubes.count (fun tag => evaluate .cnf rows (Sum.elim w tag))) := by
  have counted := OrdinaryCNF.count_of_equiv _ (ordinaryWitnesses rows)
    (FiniteModels.filterEnumeration ((CanonicalColumns.columns b).product (CanonicalColumns.columns h))
      (fun pair => evaluate .cnf rows (Sum.elim pair.1 pair.2)))
  rw [FiniteModels.filterEnumeration_length] at counted
  change EncodingBounds.modelCount (b+h) (PalomarBridge.formula (FiniteCNF.formula (b+h) (flatten rows)))=_ at counted
  exact counted.trans (FiniteRegions.card_product _ _ _)

def retain (b h : Nat) : Fin b → Fin (b+h) := Fin.castAdd h

theorem restore {b h : Nat} (target : Fin (b+h) → Bool) :
    Fin.addCases (fun i : Fin b => target (Fin.castAdd h i)) (fun i : Fin h => target (Fin.natAdd b i))=target :=
  (PrivateLayout.join b h Bool).encode_decode target

theorem restore_source {b h : Nat} (target : Fin (b+h) → Bool) (w : Fin b → Bool)
    (same : MajorityClosure.project (retain b h) target=w) :
    Fin.addCases w (fun i : Fin h => target (Fin.natAdd b i))=target := by
  have restored := restore target
  change Fin.addCases (MajorityClosure.project (retain b h) target) _=target at restored
  rw [same] at restored
  exact restored

def fiberWitnesses {b h : Nat} (rows : Formula (Fin (b+h))) (w : Fin b → Bool) :
    WitnessEquiv {tag : Fin h → Bool // evaluate .cnf (split rows) (Sum.elim w tag)=true}
      (CountedFibers.Models rows (retain b h) w) where
  encode tag := ⟨Fin.addCases w tag.val,(CountedFibers.predicate_iff _ _ _ _).mpr
    ⟨(split_truth rows w tag.val) ▸ tag.property,by funext i;simp [MajorityClosure.project,retain]⟩⟩
  decode target := ⟨fun i => target.val (Fin.natAdd b i),by
    rw [split_truth,restore_source target.val w ((CountedFibers.predicate_iff _ _ _ _).mp target.property).2]
    exact ((CountedFibers.predicate_iff _ _ _ _).mp target.property).1⟩
  decode_encode tag := by apply Subtype.ext;funext i;simp
  encode_decode target := Subtype.ext (restore_source target.val w ((CountedFibers.predicate_iff _ _ _ _).mp target.property).2)

theorem fiber_count {b h : Nat} (rows : Formula (Fin (b+h))) (w : Fin b → Bool) :
    MajorityClosure.fiberCount rows (retain b h) w=
      CountCubes.count (fun tag => evaluate .cnf (split rows) (Sum.elim w tag)) := by
  have counted := CountedFibers.count_of_equiv rows (retain b h) w (fiberWitnesses rows w)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns h)
      (fun tag => evaluate .cnf (split rows) (Sum.elim w tag)))
  exact counted.trans (FiniteModels.filterEnumeration_length _ _)

theorem flat_fiber_count {b h : Nat} (rows : Formula (Sum (Fin b) (Fin h))) (w : Fin b → Bool) :
    MajorityClosure.fiberCount (flatten rows) (retain b h) w=
      CountCubes.count (fun tag => evaluate .cnf rows (Sum.elim w tag)) := by
  rw [fiber_count]
  apply congrArg CountCubes.count
  funext tag
  rw [split_truth,flatten_truth]

end NPFormal.FiniteCNFSlices
