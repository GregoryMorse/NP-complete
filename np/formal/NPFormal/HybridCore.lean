import NPFormal.MixedBlocks
import NPFormal.ClausePrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.HybridCompiler
open GadgetSubstitution FunctionalBlocks GuardedPrograms MixedBlocks

def arithmetic {n : Nat} : Piece n → Bool
  | .clause _ => false
  | .arithmetic _ _ _ _ _ => true

def hasArithmetic {n : Nat} (pieces : List (Piece n)) : Bool := pieces.any arithmetic

def directClauses {n : Nat} (pieces : List (Piece n)) : Formula (Fin n) :=
  pieces.filterMap (fun piece => match piece with | .clause row => some row | .arithmetic _ _ _ _ _ => none)

theorem direct_semantics {n : Nat} (pieces : List (Piece n)) (none : hasArithmetic pieces=false) (w : Fin n → Bool) :
    evaluate .cnf (directClauses pieces) w=pieces.all (fun piece => accepts piece w) := by
  induction pieces with
  | nil => rfl
  | cons piece rest ih =>
    cases piece with
    | clause row =>
      have tail : hasArithmetic rest=false := by simpa [hasArithmetic,arithmetic] using none
      change evaluate .cnf (row::directClauses rest) w=_
      simpa only [evaluate,rowTruth,accepts,List.all_cons,List.any_map,Function.comp_def,id_eq] using
        congrArg (fun flag => row.any (fun l => l.eval w) && flag) (ih tail)
    | arithmetic bitCount terms bound small capacity => simp [hasArithmetic,arithmetic] at none

theorem direct_costs {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (none : hasArithmetic pieces=false) :
    ClausePrograms.helpers widthThree (directClauses pieces)=(pieces.map (helpers widthThree)).sum ∧
    (directClauses pieces).length+3*ClausePrograms.helpers widthThree (directClauses pieces)=
      (pieces.map (clauses widthThree)).sum ∧
    ((directClauses pieces).map List.length).sum+6*ClausePrograms.helpers widthThree (directClauses pieces)=
      (pieces.map (literals widthThree)).sum := by
  induction pieces with
  | nil => simp [directClauses,ClausePrograms.helpers]
  | cons piece rest ih =>
    cases piece with
    | clause row =>
      have tail : hasArithmetic rest=false := by simpa [hasArithmetic,arithmetic] using none
      have later := ih tail
      simp only [directClauses,List.filterMap_cons,List.map_cons,List.sum_cons,List.length_cons,
        ClausePrograms.helpers,Nat.mul_add,helpers,clauses,literals]
      dsimp only [directClauses,ClausePrograms.helpers] at later
      omega
    | arithmetic bitCount terms bound small capacity => simp [hasArithmetic,arithmetic] at none

theorem direct_widths {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) (none : hasArithmetic pieces=false) :
    (directClauses pieces).map (fun row => if widthThree then min 3 row.length else row.length)=
      pieces.map (MixedBlocks.width widthThree) := by
  induction pieces with
  | nil => rfl
  | cons piece rest ih =>
    cases piece with
    | clause row =>
      have tail : hasArithmetic rest=false := by simpa [hasArithmetic,arithmetic] using none
      simpa only [directClauses,List.filterMap_cons,List.map_cons,MixedBlocks.width] using
        congrArg (List.cons (if widthThree then min 3 row.length else row.length)) (ih tail)
    | arithmetic bitCount terms bound small capacity => simp [hasArithmetic,arithmetic] at none

theorem arithmetic_width {n : Nat} (widthThree : Bool) (pieces : List (Piece n))
    (present : hasArithmetic pieces=true) : 3≤MixedBlocks.maximum widthThree pieces := by
  obtain ⟨piece,member,good⟩ := List.any_eq_true.mp present
  have bound := MixedBlocks.member_width widthThree pieces piece member
  cases piece with
  | clause row => simp [arithmetic] at good
  | arithmetic bitCount terms value small capacity => exact bound

def constant {n : Nat} (pieces : List (Piece n)) : Nat := if hasArithmetic pieces then 1 else 0

structure Totals where
  weightedBits : Nat := 0
  comparisonGates : Nat := 0
  zeroChecks : Nat := 0
  clauseCount : Nat := 0
  clauseLiterals : Nat := 0
  prefixHelpers : Nat := 0

def totals {n : Nat} (widthThree : Bool) : List (Piece n) → Totals
  | [] => {}
  | piece::rest =>
    let later := totals widthThree rest
    match piece with
    | .clause row =>
      {later with
        clauseCount := later.clauseCount+1
        clauseLiterals := later.clauseLiterals+row.length
        prefixHelpers := later.prefixHelpers+PrefixClauses.extras widthThree row}
    | .arithmetic bitCount terms bound _ _ =>
      {later with
        weightedBits := later.weightedBits+bitCount*terms.length
        comparisonGates := later.comparisonGates+(bitCount-1)
        zeroChecks := later.zeroChecks+ConstantComparison.zeroDigits bitCount bound}

theorem total_costs {n : Nat} (widthThree : Bool) (pieces : List (Piece n)) :
    (pieces.map (helpers widthThree)).sum=3*(totals widthThree pieces).weightedBits+
      (totals widthThree pieces).comparisonGates+(totals widthThree pieces).prefixHelpers ∧
    (pieces.map (clauses widthThree)).sum=10*(totals widthThree pieces).weightedBits+
      3*(totals widthThree pieces).comparisonGates+(totals widthThree pieces).zeroChecks+
      (totals widthThree pieces).clauseCount+3*(totals widthThree pieces).prefixHelpers ∧
    (pieces.map (literals widthThree)).sum=30*(totals widthThree pieces).weightedBits+
      7*(totals widthThree pieces).comparisonGates+2*(totals widthThree pieces).zeroChecks+
      (totals widthThree pieces).clauseLiterals+6*(totals widthThree pieces).prefixHelpers := by
  induction pieces with
  | nil => simp [totals]
  | cons piece rest ih =>
    cases piece <;>
      simp only [totals,List.map_cons,List.sum_cons,helpers,clauses,literals,Nat.mul_add,Nat.mul_assoc] <;> omega

end NPFormal.HybridCompiler
