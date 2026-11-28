import NPFormal.FullAdder.Examples
import NPFormal.FullAdder.Catalogue5
import NPFormal.FullAdderCell
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true
set_option maxHeartbeats 100000000
set_option maxRecDepth 100000

namespace NPFormal.FullAdderBounds
open GadgetSubstitution RepresentationChecker

/- Retain the five distinct boundary coordinates (a,b,c,sum,carry). Helpers
   follow them. Other codecs and widths do not satisfy this template. -/
abbrev Valid (helpers required : Nat) (rows : Formula (Fin (5+helpers))) : Prop :=
  CatalogueBridge.FormulaValid .cnf (List.range (2^(5+helpers)))
    FullAdder.Catalogue5.project FullAdder.Catalogue5.wanted required none rows

theorem decision_size (rows : Formula (Fin 6)) (width : ∀ row ∈ rows, row.length ≤ 3)
    (valid : Valid 1 1 rows) : 10 ≤ rows.length ∧ 30 ≤ (rows.map List.length).sum := by
  exact BoundedCatalogue.size_lower FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries
    FullAdder.Catalogue6.holds FullAdder.Catalogue6.weight 233 3 FullAdder.Catalogue6.represent
    FullAdder.Catalogue6.reflected FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 none
    (by decide) ⟨0,by decide +kernel⟩ 10 30 FullAdder.Catalogue6.positive
    FullAdder.Bounds6.m9PrefixTrace FullAdder.Bounds6.l29PrefixTrace
    FullAdder.Bounds6.m9PrefixChecked FullAdder.Bounds6.l29PrefixChecked rows width valid

theorem strict_size (rows : Formula (Fin 7)) (width : ∀ row ∈ rows, row.length ≤ 3)
    (valid : Valid 2 2 rows) : 10 ≤ rows.length ∧ 30 ≤ (rows.map List.length).sum := by
  exact BoundedCatalogue.size_lower FullAdder.Catalogue7.worlds FullAdder.Catalogue7.boundaries
    FullAdder.Catalogue7.holds FullAdder.Catalogue7.weight 379 3 FullAdder.Catalogue7.represent
    FullAdder.Catalogue7.reflected FullAdder.Catalogue7.project FullAdder.Catalogue7.wanted 2 none
    (by decide) ⟨0,by decide +kernel⟩ 10 30 FullAdder.Catalogue7.positive
    FullAdder.Bounds7.m9PrefixTrace FullAdder.Bounds7.l29PrefixTrace
    FullAdder.Bounds7.m9PrefixChecked FullAdder.Bounds7.l29PrefixChecked rows width valid

theorem no_helper_checked : RepresentationChecker.check FullAdder.Catalogue5.holds
    FullAdder.Catalogue5.worlds FullAdder.Catalogue5.boundaries FullAdder.Catalogue5.project
    FullAdder.Catalogue5.wanted 1 none FullAdder.Catalogue5.positive (List.range 131) = true := by
  decide +kernel

theorem no_helper (rows : Formula (Fin 5)) (width : ∀ row ∈ rows, row.length ≤ 3) :
    ¬ Valid 0 1 rows :=
  BoundedCatalogue.infeasible .cnf FullAdder.Catalogue5.worlds FullAdder.Catalogue5.boundaries
    FullAdder.Catalogue5.holds FullAdder.Catalogue5.weight 131 3 FullAdder.Catalogue5.represent
    FullAdder.Catalogue5.reflected FullAdder.Catalogue5.project FullAdder.Catalogue5.wanted 1 none
    FullAdder.Catalogue5.positive no_helper_checked rows width

theorem no_one_helper_strict_checked : RepresentationChecker.check FullAdder.Catalogue6.holds
    FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries FullAdder.Catalogue6.project
    FullAdder.Catalogue6.wanted 2 none FullAdder.Catalogue6.positive (List.range 233) = true := by
  decide +kernel

theorem no_one_helper_strict (rows : Formula (Fin 6)) (width : ∀ row ∈ rows, row.length ≤ 3) :
    ¬ Valid 1 2 rows :=
  BoundedCatalogue.infeasible .cnf FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries
    FullAdder.Catalogue6.holds FullAdder.Catalogue6.weight 233 3 FullAdder.Catalogue6.represent
    FullAdder.Catalogue6.reflected FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 2 none
    FullAdder.Catalogue6.positive no_one_helper_strict_checked rows width

theorem helper_lower {h : Nat} (rows : Formula (Fin (5+h)))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid h 1 rows) : 1 ≤ h := by
  cases h with
  | zero => exact False.elim (no_helper rows width valid)
  | succ h => omega

theorem strict_helper_lower {h : Nat} (rows : Formula (Fin (5+h)))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid h 2 rows) : 2 ≤ h := by
  cases h with
  | zero =>
    have weaker := CatalogueBridge.lower_requirement .cnf (List.range (2^5))
      FullAdder.Catalogue5.project FullAdder.Catalogue5.wanted 2 1 none (by decide) rows valid
    exact False.elim (no_helper rows width weaker)
  | succ h =>
    cases h with
    | zero => exact False.elim (no_one_helper_strict rows width valid)
    | succ h => omega

theorem decision_pareto {h : Nat} (rows : Formula (Fin (5+h)))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid h 1 rows)
    (variableBudget : 5+h ≤ 6) : 5+h=6 ∧ 10 ≤ rows.length ∧ 30 ≤ (rows.map List.length).sum := by
  have lower := helper_lower rows width valid
  have helpers : h=1 := by omega
  subst h
  exact ⟨rfl,decision_size rows width valid⟩

theorem strict_pareto {h : Nat} (rows : Formula (Fin (5+h)))
    (width : ∀ row ∈ rows, row.length ≤ 3) (valid : Valid h 2 rows)
    (variableBudget : 5+h ≤ 7) : 5+h=7 ∧ 10 ≤ rows.length ∧ 30 ≤ (rows.map List.length).sum := by
  have lower := strict_helper_lower rows width valid
  have helpers : h=2 := by omega
  subst h
  exact ⟨rfl,strict_size rows width valid⟩

def permutation : WitnessEquiv (Fin 6) (Fin 6) where
  encode i := if i=3 then 5 else if i=4 then 3 else if i=5 then 4 else i
  decode i := if i=3 then 4 else if i=4 then 5 else if i=5 then 3 else i
  decode_encode := by decide +kernel
  encode_decode := by decide +kernel

def sourceA : Signed (Fin 3) := ⟨0,true⟩
def sourceB : Signed (Fin 3) := ⟨1,true⟩
def sourceC : Signed (Fin 3) := ⟨2,true⟩

def construction : Formula (Fin 6) :=
  FiniteCNF.reindex permutation (FullAdderCell.rows sourceA sourceB sourceC)

def strictConstruction : Formula (Fin 7) := CNFFreeBit.rows construction

theorem construction_width : ∀ row ∈ construction, row.length ≤ 3 :=
  substitution_width (fun v => ⟨permutation.encode v,true⟩)
    (FullAdderCell.rows sourceA sourceB sourceC) 3
    (fun row member => Nat.le_of_eq ((FullAdderCell.parameters sourceA sourceB sourceC).2.2.2 row member))

theorem strict_width : ∀ row ∈ strictConstruction, row.length ≤ 3 :=
  CNFFreeBit.width construction construction_width

def rawWitnesses : WitnessEquiv (Fin 3 → Bool)
    {w : Fin 6 → Bool // evaluate .cnf construction w = true} :=
  (FullAdderCell.witnesses sourceA sourceB sourceC).trans
    (FiniteCNF.reindexWitnesses permutation (FullAdderCell.rows sourceA sourceB sourceC))

def ordinaryWitnesses : WitnessEquiv (Fin 3 → Bool)
    (Solutions satProblem (FiniteCNF.formula 6 construction)) :=
  rawWitnesses.trans (FiniteCNF.formulaWitnesses 6 construction)

def strictWitnesses : WitnessEquiv ((Fin 3 → Bool) × Bool)
    (Solutions satProblem (FiniteCNF.formula 7 strictConstruction)) :=
  (rawWitnesses.product (WitnessEquiv.refl Bool)).trans
    ((CNFFreeBit.modelEquiv construction).symm.trans (FiniteCNF.formulaWitnesses 7 strictConstruction))

theorem construction_parameters : construction.length=10 ∧ (construction.map List.length).sum=30 := by
  simp [construction,FiniteCNF.reindex,substitute,List.map_map,Function.comp_def,FullAdderCell.rows]

theorem strict_parameters : strictConstruction.length=10 ∧ (strictConstruction.map List.length).sum=30 := by
  have unchanged := CNFFreeBit.parameters construction
  exact ⟨unchanged.1.trans construction_parameters.1,unchanged.2.trans construction_parameters.2⟩

theorem exact_count : EncodingBounds.modelCount 6 (PalomarBridge.formula (FiniteCNF.formula 6 construction)) = 8 := by
  have equal := OrdinaryCNF.count_of_equiv (FiniteCNF.formula 6 construction) ordinaryWitnesses
    (CanonicalColumns.columns 3)
  simpa [CanonicalColumns.columns_length,FiniteCNF.formula] using equal

theorem strict_count : EncodingBounds.modelCount 7 (PalomarBridge.formula (FiniteCNF.formula 7 strictConstruction)) = 16 := by
  have equal := OrdinaryCNF.count_of_equiv (FiniteCNF.formula 7 strictConstruction) strictWitnesses
    ((CanonicalColumns.columns 3).product BooleanGadgets.boolEnumeration)
  simpa [Enumeration.product_length,CanonicalColumns.columns_length,FiniteCNF.formula,
    BooleanGadgets.boolEnumeration] using equal

theorem construction_counted : BoundedCatalogue.countedCheck .cnf FullAdder.Catalogue6.worlds
    FullAdder.Catalogue6.boundaries FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 construction = true := by
  decide +kernel

theorem strict_counted : BoundedCatalogue.countedCheck .cnf FullAdder.Catalogue7.worlds
    FullAdder.Catalogue7.boundaries FullAdder.Catalogue7.project FullAdder.Catalogue7.wanted 2 strictConstruction = true := by
  decide +kernel

theorem construction_valid : CatalogueBridge.FormulaValid .cnf FullAdder.Catalogue6.worlds
    FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 (some 1) construction := by
  apply BoundedCatalogue.counted_sound .cnf FullAdder.Catalogue6.worlds FullAdder.Catalogue6.boundaries
    FullAdder.Catalogue6.project FullAdder.Catalogue6.wanted 1 construction ?_ construction_counted
  intro x hx
  have bound : x < 32 := of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) hx).1
  exact List.mem_range.mpr bound

theorem strict_valid : CatalogueBridge.FormulaValid .cnf FullAdder.Catalogue7.worlds
    FullAdder.Catalogue7.project FullAdder.Catalogue7.wanted 2 (some 2) strictConstruction := by
  apply BoundedCatalogue.counted_sound .cnf FullAdder.Catalogue7.worlds FullAdder.Catalogue7.boundaries
    FullAdder.Catalogue7.project FullAdder.Catalogue7.wanted 2 strictConstruction ?_ strict_counted
  intro x hx
  have bound : x < 32 := of_decide_eq_true (Eq.mp (Bool.and_eq_true _ _) hx).1
  exact List.mem_range.mpr bound

end NPFormal.FullAdderBounds
