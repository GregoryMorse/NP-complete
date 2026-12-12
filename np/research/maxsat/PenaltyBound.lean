import PenaltyTape
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PenaltyBound
open GadgetSubstitution FunctionalBlocks GuardedPrograms PenaltyTape
open CircuitCosts (Cost zero falseCost)

def accumulate {n : Nat} (s : Tape n) (bound : Nat) : ConstantComparison.Result s.dimension :=
  WeightedRows.compile (BinaryWidths.width (WeightedWords.mass s.terms)) s.terms s.rail bound

def upper {n : Nat} (s : Tape n) (bound : Nat) : PrefixClauses.Result n :=
  if bound<WeightedWords.mass s.terms then
    let tail := accumulate s bound
    ⟨tail.dimension,concat s.script tail.script⟩
  else ⟨s.dimension,s.script⟩

theorem upper_valid {n : Nat} (s : Tape n) (bound : Nat) (w : Fin n → Bool)
    (rail : s.railValue w=false) :
    valid (upper s bound).script w=(valid s.script w && decide (s.total w≤bound)) := by
  by_cases active : bound<WeightedWords.mass s.terms
  · have fits := BinaryWidths.fits (WeightedWords.mass s.terms)
    rw [upper,ite_eq_left active,concat_valid]
    change (valid s.script w && valid (accumulate s bound).script (s.world w))=_
    unfold accumulate
    rw [WeightedRows.integer_valid _ _ _ _ (Nat.lt_trans active fits) fits _ rail]
    rfl
  · have small : s.total w≤bound := Nat.le_trans (WeightedWords.total_le_mass _ _) (Nat.le_of_not_gt active)
    rw [upper,ite_eq_right active]
    simp [small]

def suffixCost (m count bound : Nat) : Cost :=
  if bound<m then
    let w := BinaryWidths.width m
    let z := ConstantComparison.zeroDigits w bound
    ⟨3*w*count+(w-1),10*w*count+3*(w-1)+z,30*w*count+7*(w-1)+2*z⟩
  else zero

theorem upper_shape {n : Nat} (s : Tape n) (bound : Nat) (c : Cost) (base : shape s.script c) :
    shape (upper s bound).script
      (c.add (suffixCost (WeightedWords.mass s.terms) s.terms.length bound)) := by
  by_cases active : bound<WeightedWords.mass s.terms
  · have sizes := WeightedRows.parameters (BinaryWidths.width (WeightedWords.mass s.terms)) s.terms s.rail bound
    rw [upper,ite_eq_left active,suffixCost,ite_eq_left active]
    apply concat_shape s.script (accumulate s bound).script _ _ base
    refine ⟨?_,sizes.2.1,sizes.2.2⟩
    simpa [accumulate,Nat.add_assoc] using sizes.1
  · rw [upper,ite_eq_right active,suffixCost,ite_eq_right active]
    simpa [TableScript.Cost.add,shape] using base

theorem upper_bounded {n : Nat} (s : Tape n) (bound : Nat) (base : Bounded s.script 3) :
    Bounded (upper s bound).script 3 := by
  by_cases active : bound<WeightedWords.mass s.terms
  · rw [upper,ite_eq_left active]
    exact concat_bounded s.script (accumulate s bound).script 3 base (WeightedRows.bounded _ _ _ _)
  · rw [upper,ite_eq_right active]
    exact base

def compile {n : Nat} (narrow : Bool) (xs : List (Row n)) (bound : Nat) : PrefixClauses.Result n :=
  upper (run narrow (initial n) xs) bound

theorem semantics {n : Nat} (narrow : Bool) (xs : List (Row n)) (bound : Nat) (w : Fin n → Bool) :
    valid (compile narrow xs bound).script w=(guardsOK xs w && decide (loss xs w≤bound)) := by
  have facts := run_semantics narrow (initial n) xs w (initial_off n w)
  have unit : valid (initial n).script w=true := rfl
  have noTerms : (initial n).total w=0 := rfl
  rw [compile,upper_valid _ _ w facts.1,facts.2.1,facts.2.2,unit,noTerms]
  simp

theorem sizes {n : Nat} (narrow : Bool) (xs : List (Row n)) (bound : Nat) :
    shape (compile narrow xs bound).script ((falseCost.add (actionsCost narrow xs)).add
      (suffixCost (mass xs) (charges xs) bound)) := by
  have sizes := run_counts narrow (initial n) xs
  have all := upper_shape (run narrow (initial n) xs) bound _ (run_shape _ _ _ _ (initial_shape n))
  rw [sizes.1,sizes.2] at all
  simpa only [compile,initial,WeightedWords.mass,List.map_nil,List.sum_nil,List.length_nil,Nat.zero_add] using all

theorem bounded {n : Nat} (xs : List (Row n)) (bound : Nat) : Bounded (compile true xs bound).script 3 :=
  upper_bounded _ _ (run_bounded _ _ _ (initial_bounded n) rfl)

end NPFormal.PenaltyBound
