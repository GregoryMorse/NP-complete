import MaxSatPenaltyRows
import PenaltyBound
import NPFormal.FiniteResolution
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.MaxSatCNF
open MaxSatBridge MaxSatPenaltyRows PenaltyTape GuardedPrograms

structure Result (A : Type) (narrow : Bool) where
  formula : CNF
  witnesses : WitnessEquiv A (Solutions satProblem formula)
  width : narrow=true → ∀ row∈formula.clauses,row.length≤3

def impossible : CNF := ⟨0,[[]]⟩

def reject {A : Type} (narrow : Bool) (empty : A → False) : Result A narrow :=
  ⟨impossible,FiniteResolution.empty empty (fun w => by
    have bad := (PalomarBridge.satisfied_iff_all impossible w.val).mp w.property
    cases bad),by
    intro _ row member
    change row∈[[]] at member
    obtain rfl := List.mem_singleton.mp member
    decide⟩

def cube (n : Nat) : CNF := ⟨n,[]⟩

def unconstrained (narrow : Bool) (n : Nat) (accept : (Fin n → Bool) → Prop)
    (all : ∀ w,accept w) : Result {w // accept w} narrow :=
  ⟨cube n,(WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w =>
    ⟨fun _ => (PalomarBridge.satisfied_iff_all (cube n) w).mpr (by simp [cube]),fun _ => all w⟩),by
    intro _ row member
    exact False.elim (List.not_mem_nil member)⟩

def live {n : Nat} (narrow : Bool) (xs : List (Row n)) (bound : Nat)
    (accept : (Fin n → Bool) → Prop)
    (correct : ∀ w,accept w ↔ guardsOK xs w=true ∧ loss xs w≤bound) :
    Result {w // accept w} narrow := by
  let t := PenaltyBound.compile narrow xs bound
  let e := (WitnessEquiv.refl (Fin n → Bool)).restrict accept
    (fun w => valid t.script w=true) (fun w => by
      change accept w ↔ valid t.script w=true
      rw [correct,PenaltyBound.semantics,Bool.and_eq_true,decide_eq_true_eq])
  refine ⟨output t.script,e.trans (MemoizedPrograms.cachedWitnesses _),?_⟩
  intro h
  subst narrow
  intro row member
  obtain ⟨clause,found,rfl⟩ := List.mem_map.mp member
  change (clause.map (fun l => (⟨l.var,l.positive⟩ : Literal t.dimension))).length≤3
  simpa only [List.length_map] using GuardedPrograms.width t.script 3 (PenaltyBound.bounded xs bound) clause found

theorem unweighted_live (p : Threshold) (positive : 0<p.minimum)
    (possible : p.minimum≤(nonemptyCount p.tape : Int)) (w : Fin p.tape.n → Bool) :
    MaxSatBridge.accepts p w ↔ guardsOK (unweightedRows p.tape) w=true ∧
      loss (unweightedRows p.tape) w≤p.tape.clauses.length-p.minimum.toNat := by
  have stats := unweighted_semantics p.tape w
  rw [stats.1,stats.2.1]
  simp only [eq_self,true_and]
  have inside : nonemptyCount p.tape≤p.tape.clauses.length := List.length_filter_le _ _
  have partition := score_partition p.tape w
  have value : (p.minimum.toNat : Int)=p.minimum := Int.toNat_of_nonneg (by omega)
  unfold MaxSatBridge.accepts
  omega

def unweightedBuild (p : Threshold) (narrow : Bool) : Result (Solutions maxsatProblem p) narrow :=
  if trivialBound : p.minimum≤0 then unconstrained narrow p.tape.n (MaxSatBridge.accepts p) (fun w => by
    change p.minimum≤(score p.tape w : Int)
    omega)
  else if outOfRange : (nonemptyCount p.tape : Int)<p.minimum then reject narrow (fun w => by
    have max := score_le_live p.tape w.val
    have yes : p.minimum≤(score p.tape w.val : Int) := w.property
    omega)
  else live narrow (unweightedRows p.tape) (p.tape.clauses.length-p.minimum.toNat) (MaxSatBridge.accepts p)
    (unweighted_live p (Int.lt_of_not_ge trivialBound) (Int.le_of_not_gt outOfRange))

def remaining (p : Weighted) := p.budget-baseline p

def active (p : Weighted) : Bool := decide (remaining p<ceiling p)

theorem weighted_live (p : Weighted) (fits : baseline p≤p.budget) (w : Fin p.tape.n → Bool) :
    weightedAccepts p w ↔ guardsOK (weightedRows p (active p)) w=true ∧
      loss (weightedRows p (active p)) w≤remaining p := by
  rw [weightedAccepts,weighted_guard,split_score,weighted_loss]
  apply and_congr Iff.rfl
  have limit := variable_le_ceiling p w
  by_cases live : remaining p<ceiling p
  · have yes : active p=true := decide_eq_true live
    rw [yes]
    simp only [eq_self,ite_true,remaining]
    omega
  · have no : active p=false := decide_eq_false live
    rw [no]
    simp only [Bool.false_eq_true,ite_false,Nat.zero_le,iff_true,remaining]
    change ¬p.budget-baseline p<ceiling p at live
    omega

def weightedBuild (p : Weighted) (narrow : Bool) : Result (Solutions weightedProblem p) narrow :=
  if noHard : hardEmpty p=true then reject narrow (fun w => hard_impossible p w.val noHard w.property)
  else if exceeds : p.budget<baseline p then reject narrow (fun w => by
    have yes := w.property.2
    have fixed := split_score p w.val
    omega)
  else live narrow (weightedRows p (active p)) (remaining p) (weightedAccepts p)
    (weighted_live p (Nat.le_of_not_gt exceeds))

def maxSat : ParsimoniousReduction maxsatProblem satProblem where
  map p := (unweightedBuild p false).formula
  witnesses p := (unweightedBuild p false).witnesses

def maxThree : ParsimoniousReduction maxsatProblem NumericRoutes.threeSatProblem where
  map p := ⟨(unweightedBuild p true).formula,(unweightedBuild p true).width rfl⟩
  witnesses p := (unweightedBuild p true).witnesses

def weightedSat : ParsimoniousReduction weightedProblem satProblem where
  map p := (weightedBuild p false).formula
  witnesses p := (weightedBuild p false).witnesses

def weightedThree : ParsimoniousReduction weightedProblem NumericRoutes.threeSatProblem where
  map p := ⟨(weightedBuild p true).formula,(weightedBuild p true).width rfl⟩
  witnesses p := (weightedBuild p true).witnesses

end NPFormal.MaxSatCNF
