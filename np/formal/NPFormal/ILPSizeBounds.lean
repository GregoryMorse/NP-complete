import NPFormal.ILPFrontend
import NPFormal.WeightedRowCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ILPSizeBounds
open BinaryILP MixedBlocks

def pieceCost {n : Nat} (three : Bool) (piece : Piece n) : Fin 3 → Nat :=
  WeightedRowCosts.vector (helpers three piece) (clauses three piece) (literals three piece)

def rowCost {n : Nat} (prefer three : Bool) (r : Row n) : Fin 3 → Nat :=
  match ILPFrontend.build prefer r with | none => fun _ => 0 | some piece => pieceCost three piece

theorem clause_nonempty {n : Nat} (r : Row n) (_active : 0<RowClauseBridge.degree r)
    (possible : ClausalFrontend.rowImpossible r=false)
    (small : WeightedClause.lightMass (List.finRange n) (RowClauseBridge.weights r) (RowClauseBridge.degree r).toNat<
      (RowClauseBridge.degree r).toNat) : 0<(ILPFrontend.clause r).length := by
  have full : (RowClauseBridge.degree r).toNat≤ClausalFrontend.totalWeight r :=
    Nat.le_of_not_gt (of_decide_eq_false possible)
  have allTrue : WeightedClause.value (List.finRange n) (RowClauseBridge.weights r) (fun _ => true)=
      ClausalFrontend.totalWeight r := by
    simp [WeightedClause.value,WeightedClause.indicator,ClausalFrontend.totalWeight]
  have reached := (WeightedClause.heavy_equivalence (List.finRange n) (RowClauseBridge.weights r)
    (RowClauseBridge.degree r).toNat small (fun _ => true)).mp (by rw [allTrue];exact full)
  obtain ⟨i,member,selected,_⟩ := reached
  have present : RowClauseBridge.emittedLiteral r i∈RowClauseBridge.emittedClause r :=
    List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨member,selected⟩,rfl⟩
  simpa only [ILPFrontend.clause,List.length_map] using List.length_pos_of_mem present

theorem active_dominance {n : Nat} (three : Bool) (r : Row n) (active : 0<RowClauseBridge.degree r)
    (possible : ClausalFrontend.rowImpossible r=false) :
    LayoutCosts.Below (pieceCost three (ILPFrontend.activePiece true r active possible))
      (pieceCost three (ILPFrontend.activePiece false r active possible)) := by
  have reference : ILPFrontend.activePiece false r active possible=
      .arithmetic (ArithmeticRow.bitCount r) (ArithmeticRow.terms r) (ArithmeticRow.bound r)
        (ArithmeticRow.bound_fits r active possible) (ArithmeticRow.capacity r) := by
    simp [ILPFrontend.activePiece]
  rw [reference]
  unfold ILPFrontend.activePiece
  split
  · next direct =>
    have nonempty := clause_nonempty r active possible direct.2
    have support : (ILPFrontend.clause r).length≤rowNonzeros r := by
      simpa only [ILPFrontend.clause,List.length_map] using WeightedRowCosts.retained_support r active
    have smaller := WeightedRowCosts.direct_dominance three (ILPFrontend.clause r).length (rowNonzeros r)
      (ArithmeticRow.bitCount r) (ConstantComparison.zeroDigits (ArithmeticRow.bitCount r) (ArithmeticRow.bound r))
      nonempty support (BinaryWidths.positive _)
    intro i
    simpa [pieceCost,helpers,clauses,literals,PrefixClauses.extras,WeightedRowCosts.direct,
      WeightedRowCosts.arithmetic,WeightedRowCosts.extra,ArithmeticRow.terms_length,
      Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using smaller i
  · intro i;exact Nat.le_refl _

theorem row_dominance {n : Nat} (three : Bool) (r : Row n) :
    LayoutCosts.Below (rowCost true three r) (rowCost false three r) := by
  by_cases vacuous : RowClauseBridge.degree r≤0
  · intro i;simp [rowCost,ILPFrontend.build,vacuous]
  · by_cases possible : ClausalFrontend.rowImpossible r=false
    · simpa only [rowCost,ILPFrontend.build,dite_eq_right vacuous,dite_eq_left possible] using
        active_dominance three r (by omega) possible
    · intro i
      simp only [rowCost,ILPFrontend.build,dite_eq_right vacuous,dite_eq_right possible]
      exact Nat.le_refl _

theorem sum_costs {n : Nat} (prefer three : Bool) (sourceRows : List (Row n)) (i : Fin 3) :
    ((ILPFrontend.piecesFor prefer sourceRows).map (fun piece => pieceCost three piece i)).sum=
      (sourceRows.map (fun r => rowCost prefer three r i)).sum := by
  induction sourceRows with
  | nil => rfl
  | cons r rest ih =>
    rw [ILPFrontend.piecesFor_cons]
    cases built : ILPFrontend.build prefer r with
    | none => simpa only [List.map_cons,List.sum_cons,rowCost,built,Nat.zero_add] using ih
    | some piece =>
      simpa only [List.map_cons,List.sum_cons,rowCost,built] using
        congrArg (fun value => pieceCost three piece i+value) ih

theorem summed_dominance {n : Nat} (three : Bool) (sourceRows : List (Row n)) (i : Fin 3) :
    ((ILPFrontend.piecesFor true sourceRows).map (fun piece => pieceCost three piece i)).sum≤
      ((ILPFrontend.piecesFor false sourceRows).map (fun piece => pieceCost three piece i)).sum := by
  rw [sum_costs,sum_costs]
  induction sourceRows with
  | nil => exact Nat.le_refl _
  | cons r rest ih => exact Nat.add_le_add (row_dominance three r i) ih

theorem reference_arithmetic {n : Nat} (r : Row n) (piece : Piece n)
    (built : ILPFrontend.build true r=some piece) (good : HybridCompiler.arithmetic piece=true) :
    ∃ reference,ILPFrontend.build false r=some reference ∧ HybridCompiler.arithmetic reference=true := by
  unfold ILPFrontend.build at built
  split at built
  · cases built
  · next active =>
    split at built
    · next possible =>
      refine ⟨ILPFrontend.activePiece false r (by omega) possible,?_,?_⟩
      · simp [ILPFrontend.build,active,possible]
      · simp [ILPFrontend.activePiece,HybridCompiler.arithmetic]
    · cases built
      simp [HybridCompiler.arithmetic] at good

theorem arithmetic_implication (p : Instance)
    (present : HybridCompiler.hasArithmetic (ILPFrontend.pieces true p)=true) :
    HybridCompiler.hasArithmetic (ILPFrontend.pieces false p)=true := by
  obtain ⟨piece,member,good⟩ := List.any_eq_true.mp present
  obtain ⟨r,inside,built⟩ := List.mem_filterMap.mp member
  obtain ⟨reference,encoded,accepted⟩ := reference_arithmetic r piece built good
  exact List.any_eq_true.mpr ⟨reference,List.mem_filterMap.mpr ⟨r,inside,encoded⟩,accepted⟩

theorem shared_dominance (p : Instance) :
    HybridCompiler.constant (ILPFrontend.pieces true p)≤HybridCompiler.constant (ILPFrontend.pieces false p) := by
  cases flag : HybridCompiler.hasArithmetic (ILPFrontend.pieces true p) with
  | false => simp [HybridCompiler.constant,flag]
  | true => simp [HybridCompiler.constant,flag,arithmetic_implication p flag]

/-- Actual constructor comparison, including global false/vacuous shortcuts.
Raw maximum width is a separate scenario: a direct long clause can be wider. -/
theorem output_dominance (three : Bool) (p : Instance) :
    (ILPFrontend.output true three p).n≤(ILPFrontend.output false three p).n ∧
    (ILPFrontend.output true three p).clauses.length≤(ILPFrontend.output false three p).clauses.length ∧
    ((ILPFrontend.output true three p).clauses.map List.length).sum≤
      ((ILPFrontend.output false three p).clauses.map List.length).sum := by
  cases flag : ClausalFrontend.anyImpossible p with
  | true =>
    have small : ILPFrontend.output true three p=ClausalFrontend.falseCNF := by simp [ILPFrontend.output,flag]
    have large : ILPFrontend.output false three p=ClausalFrontend.falseCNF := by simp [ILPFrontend.output,flag]
    rw [small,large]
    exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | false =>
    have small := ILPFrontend.regular_parameters true three p flag
    have large := ILPFrontend.regular_parameters false three p flag
    have shared := shared_dominance p
    have variables := summed_dominance three p.rows 0
    have rows := summed_dominance three p.rows 1
    have occurrences := summed_dominance three p.rows 2
    simp only [pieceCost,WeightedRowCosts.vector,↓reduceIte] at variables rows occurrences
    change ((ILPFrontend.pieces true p).map (helpers three)).sum≤
      ((ILPFrontend.pieces false p).map (helpers three)).sum at variables
    change ((ILPFrontend.pieces true p).map (clauses three)).sum≤
      ((ILPFrontend.pieces false p).map (clauses three)).sum at rows
    change ((ILPFrontend.pieces true p).map (literals three)).sum≤
      ((ILPFrontend.pieces false p).map (literals three)).sum at occurrences
    omega

theorem id_width_dominance (three : Bool) (p : Instance) :
    BinaryWidths.width (ILPFrontend.output true three p).n≤BinaryWidths.width (ILPFrontend.output false three p).n :=
  BinaryWidths.minimum _ _ (BinaryWidths.positive _) (Nat.lt_of_le_of_lt (output_dominance three p).1 (BinaryWidths.fits _))

end NPFormal.ILPSizeBounds
