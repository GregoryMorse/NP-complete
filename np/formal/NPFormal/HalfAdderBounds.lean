import NPFormal.HalfAdderCell
import NPFormal.HalfAdder.Bounds4
import NPFormal.HalfAdder.Bounds5
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000

namespace NPFormal.HalfAdderBounds
open GadgetSubstitution RepresentationChecker

abbrev Valid (h q : Nat) (rows : Formula (Fin (4+h))) : Prop :=
  CatalogueBridge.FormulaValid .cnf (List.range (2^(4+h)))
    HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted q none rows

theorem decision_size (rows : Formula (Fin 4))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid 0 1 rows) :
    6 ≤ rows.length ∧ 16 ≤ (rows.map List.length).sum := by
  exact BoundedCatalogue.size_lower HalfAdder.Catalogue4.worlds HalfAdder.Catalogue4.boundaries
    HalfAdder.Catalogue4.holds HalfAdder.Catalogue4.weight 65 3 HalfAdder.Catalogue4.represent
    HalfAdder.Catalogue4.reflected HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted 1 none
    (by decide) ⟨0,by decide +kernel⟩ 6 16 HalfAdder.Catalogue4.positive
    HalfAdder.Bounds4.m5Trace HalfAdder.Bounds4.l15Trace
    HalfAdder.Bounds4.m5Checked HalfAdder.Bounds4.l15Checked rows width valid

theorem strict_size (rows : Formula (Fin 5))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid 1 2 rows) :
    6 ≤ rows.length ∧ 16 ≤ (rows.map List.length).sum := by
  exact BoundedCatalogue.size_lower HalfAdder.Catalogue5.worlds HalfAdder.Catalogue5.boundaries
    HalfAdder.Catalogue5.holds HalfAdder.Catalogue5.weight 131 3 HalfAdder.Catalogue5.represent
    HalfAdder.Catalogue5.reflected HalfAdder.Catalogue5.project HalfAdder.Catalogue5.wanted 2 none
    (by decide) ⟨0,by decide +kernel⟩ 6 16 HalfAdder.Catalogue5.positive
    HalfAdder.Bounds5.m5Trace HalfAdder.Bounds5.l15Trace
    HalfAdder.Bounds5.m5Checked HalfAdder.Bounds5.l15Checked rows width valid

theorem no_helper_strict_checked : RepresentationChecker.check HalfAdder.Catalogue4.holds
    HalfAdder.Catalogue4.worlds HalfAdder.Catalogue4.boundaries HalfAdder.Catalogue4.project
    HalfAdder.Catalogue4.wanted 2 none HalfAdder.Catalogue4.positive (List.range 65) = true := by
  decide +kernel

theorem no_helper_strict (rows : Formula (Fin 4))
    (width : ∀ row ∈ rows, row.length ≤ 3) : ¬ Valid 0 2 rows :=
  BoundedCatalogue.infeasible .cnf HalfAdder.Catalogue4.worlds HalfAdder.Catalogue4.boundaries
    HalfAdder.Catalogue4.holds HalfAdder.Catalogue4.weight 65 3 HalfAdder.Catalogue4.represent
    HalfAdder.Catalogue4.reflected HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted 2 none
    HalfAdder.Catalogue4.positive no_helper_strict_checked rows width

theorem strict_helper_lower {h : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid h 2 rows) : 1 ≤ h := by
  cases h with
  | zero => exact False.elim (no_helper_strict rows width valid)
  | succ h => omega

theorem decision_pareto {h : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid h 1 rows) (budget : 4+h ≤ 4) :
    4+h=4 ∧ 6 ≤ rows.length ∧ 16 ≤ (rows.map List.length).sum := by
  have helpers : h=0 := by omega
  subst h
  exact ⟨rfl,decision_size rows width valid⟩

theorem strict_pareto {h : Nat} (rows : Formula (Fin (4+h)))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid h 2 rows) (budget : 4+h ≤ 5) :
    4+h=5 ∧ 6 ≤ rows.length ∧ 16 ≤ (rows.map List.length).sum := by
  have lower := strict_helper_lower rows width valid
  have helpers : h=1 := by omega
  subst h
  exact ⟨rfl,strict_size rows width valid⟩

def sourceA : Signed (Fin 2) := ⟨0,true⟩
def sourceB : Signed (Fin 2) := ⟨1,true⟩
def construction : Formula (Fin 4) := HalfAdderCell.rows sourceA sourceB
def strictConstruction : Formula (Fin 5) := CNFFreeBit.rows construction
def program : FunctionalBlocks.Program 2 4 := .snoc (.nil 2) (HalfAdderCell.block sourceA sourceB)

def rawWitnesses : WitnessEquiv (Fin 2 → Bool)
    {w : Fin 4 → Bool // evaluate .cnf construction w = true} :=
  FunctionalBlocks.Program.witnesses program

def ordinaryWitnesses : WitnessEquiv (Fin 2 → Bool)
    (Solutions satProblem (FiniteCNF.formula 4 construction)) :=
  rawWitnesses.trans (FiniteCNF.formulaWitnesses 4 construction)

def strictWitnesses : WitnessEquiv ((Fin 2 → Bool) × Bool)
    (Solutions satProblem (FiniteCNF.formula 5 strictConstruction)) :=
  (rawWitnesses.product (WitnessEquiv.refl Bool)).trans
    ((CNFFreeBit.modelEquiv construction).symm.trans (FiniteCNF.formulaWitnesses 5 strictConstruction))

theorem construction_parameters : construction.length=6 ∧ (construction.map List.length).sum=16 :=
  ⟨(HalfAdderCell.parameters sourceA sourceB).1,
   (HalfAdderCell.parameters sourceA sourceB).2.1⟩

theorem construction_width : ∀ row ∈ construction, row.length ≤ 3 :=
  (HalfAdderCell.parameters sourceA sourceB).2.2

theorem strict_parameters : strictConstruction.length=6 ∧ (strictConstruction.map List.length).sum=16 := by
  have unchanged := CNFFreeBit.parameters construction
  exact ⟨unchanged.1.trans construction_parameters.1,unchanged.2.trans construction_parameters.2⟩

theorem strict_width : ∀ row ∈ strictConstruction, row.length ≤ 3 :=
  CNFFreeBit.width construction construction_width

theorem exact_count : EncodingBounds.modelCount 4 (PalomarBridge.formula (FiniteCNF.formula 4 construction)) = 4 := by
  have equal := OrdinaryCNF.count_of_equiv (FiniteCNF.formula 4 construction) ordinaryWitnesses
    (CanonicalColumns.columns 2)
  simpa [FiniteCNF.formula,CanonicalColumns.columns_length] using equal

theorem strict_count : EncodingBounds.modelCount 5 (PalomarBridge.formula (FiniteCNF.formula 5 strictConstruction)) = 8 := by
  have equal := OrdinaryCNF.count_of_equiv (FiniteCNF.formula 5 strictConstruction) strictWitnesses
    ((CanonicalColumns.columns 2).product BooleanGadgets.boolEnumeration)
  simpa [FiniteCNF.formula,Enumeration.product_length,CanonicalColumns.columns_length,
    BooleanGadgets.boolEnumeration] using equal

theorem construction_counted : BoundedCatalogue.countedCheck .cnf HalfAdder.Catalogue4.worlds
    HalfAdder.Catalogue4.boundaries HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted 1 construction = true := by
  decide +kernel

theorem strict_counted : BoundedCatalogue.countedCheck .cnf HalfAdder.Catalogue5.worlds
    HalfAdder.Catalogue5.boundaries HalfAdder.Catalogue5.project HalfAdder.Catalogue5.wanted 2 strictConstruction = true := by
  decide +kernel

theorem construction_valid : CatalogueBridge.FormulaValid .cnf HalfAdder.Catalogue4.worlds
    HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted 1 (some 1) construction := by
  apply BoundedCatalogue.counted_sound .cnf HalfAdder.Catalogue4.worlds HalfAdder.Catalogue4.boundaries
    HalfAdder.Catalogue4.project HalfAdder.Catalogue4.wanted 1 construction ?_ construction_counted
  intro x hx
  have bound : x < 16 := of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) hx).1
  exact List.mem_range.mpr bound

theorem strict_valid : CatalogueBridge.FormulaValid .cnf HalfAdder.Catalogue5.worlds
    HalfAdder.Catalogue5.project HalfAdder.Catalogue5.wanted 2 (some 2) strictConstruction := by
  apply BoundedCatalogue.counted_sound .cnf HalfAdder.Catalogue5.worlds HalfAdder.Catalogue5.boundaries
    HalfAdder.Catalogue5.project HalfAdder.Catalogue5.wanted 2 strictConstruction ?_ strict_counted
  intro x hx
  have bound : x < 16 := of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) hx).1
  exact List.mem_range.mpr bound

end NPFormal.HalfAdderBounds
