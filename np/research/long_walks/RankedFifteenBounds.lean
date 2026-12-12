import NPFormal.OR4Optimality
import NPFormal.ILPCountBounds
import NPFormal.ClauseCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankedFifteenBounds
open GadgetSubstitution CountCubes

def amount (b : Nat) : Nat := 15*2^b

theorem positive (b : Nat) : 0<amount b := Nat.mul_pos (by decide) (Nat.two_pow_pos b)

/-- Every satisfiable unary CNF is a cube after units are propagated.
    The elimination kernel explicitly keeps each freed coordinate as a tag. -/
theorem unary_power {n : Nat} (rows : Formula (Fin n)) (bounded : ∀ row∈rows,row.length≤1)
    (live : 0<count (evaluate .cnf rows)) : ∃ exponent,count (evaluate .cnf rows)=2^exponent := by
  have shrink : ∀ size : Nat, ∀ tape : Formula (Fin n), (tape.map List.length).sum=size →
      (∀ row∈tape,row.length≤1) → 0<count (evaluate .cnf tape) →
      ∃ exponent,count (evaluate .cnf tape)=2^exponent := by
    intro size
    induction size using Nat.strongRecOn with
    | ind size ih =>
      intro tape length width nonzero
      classical
      by_cases existsUnit : ∃ lit,[lit]∈tape
      · obtain ⟨lit,unit⟩ := existsUnit
        let rest := UnitElimination.residual lit.var lit.positive tape
        have smaller := UnitElimination.literals_decrease lit tape unit
        have room : (rest.map List.length).sum<size := by
          change (rest.map List.length).sum+1≤_ at smaller
          omega
        have factor := UnitElimination.count_factor lit tape unit
        change count (evaluate .cnf rest)=count (evaluate .cnf tape)*2 at factor
        obtain ⟨k,models⟩ := ih _ room rest rfl
          (UnitElimination.width lit.var lit.positive tape width) (by rw [factor]; omega)
        rw [factor] at models
        cases k with
        | zero => simp at models; omega
        | succ k =>
          rw [Nat.pow_succ] at models
          exact ⟨k,by omega⟩
      · have empty : tape=[] := by
          cases tape with
          | nil => rfl
          | cons h t =>
            have short := width h (by simp)
            cases h with
            | nil => exact (CNFCubes.no_empty_clause _ nonzero (by simp)).elim
            | cons h t' =>
              cases t' with
              | nil => exact (existsUnit ⟨h,by simp⟩).elim
              | cons _ _ => simp at short
        subst tape
        refine ⟨n,?_⟩
        have full : (CanonicalColumns.columns n).values.filter (evaluate .cnf [])=
            (CanonicalColumns.columns n).values := List.filter_eq_self.mpr (fun _ _ => rfl)
        rw [count,full,CanonicalColumns.columns_length]
  exact shrink _ rows rfl bounded live

theorem width_minimum {n f : Nat} (rows : Formula (Fin n)) (live : 0<f)
    (models : count (evaluate .cnf rows)=15*f) : 2≤ClauseCosts.width rows := by
  apply Nat.le_of_not_gt
  intro small
  have bounded := (ClauseCosts.width_le rows 1).mp (by omega)
  obtain ⟨k,power⟩ := unary_power rows bounded (by rw [models]; omega)
  exact (by decide : (15 : Nat)≠1)
    (ILPCountBounds.odd_factor_power 15 f k (by decide) (models.symm.trans power))

theorem common_minima {n f : Nat} (rows : Formula (Fin n)) (live : 0<f)
    (bounded : ∀ row∈rows,row.length≤3) (models : count (evaluate .cnf rows)=15*f) :
    3≤rows.length ∧ 6≤(rows.map List.length).sum ∧ 2≤ClauseCosts.width rows :=
  ⟨OR4Optimality.clause_minimum n f live rows bounded models,
    OR4Optimality.occurrence_minimum n f live rows bounded models,width_minimum rows live models⟩

theorem exact_variables (b n : Nat) (rows : Formula (Fin n)) (bounded : ∀ row∈rows,row.length≤3)
    (models : count (evaluate .cnf rows)=amount b) : b+5≤n := by
  have pow := Nat.two_pow_pos b
  have fit := count_le (evaluate .cnf rows)
  rw [models] at fit
  apply Nat.le_of_not_gt
  intro small
  by_cases smaller : n≤b+3
  · have cap := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) smaller
    simp only [Nat.pow_add] at cap
    unfold amount at fit
    omega
  · have same : n=b+4 := by omega
    have gap := CNFDensity.gap n 3 rows bounded
    rw [models,same,show b+4-3=b+1 by omega] at gap
    simp only [amount,Nat.pow_add] at gap
    omega

theorem strict_variables (b n f : Nat) (strict : 1<f)
    (rows : Formula (Fin n)) (bounded : ∀ row∈rows,row.length≤3)
    (models : count (evaluate .cnf rows)=amount b*f) : b+6≤n := by
  have pow := Nat.two_pow_pos b
  have fit := count_le (evaluate .cnf rows)
  rw [models] at fit
  apply Nat.le_of_not_gt
  intro small
  by_cases smaller : n≤b+4
  · have cap := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) smaller
    simp only [Nat.pow_add] at cap
    have twice := Nat.mul_le_mul_left (amount b) strict
    unfold amount at fit twice
    omega
  · have same : n=b+5 := by omega
    have fTwo : f=2 := by
      by_cases more : 3≤f
      · have triple := Nat.mul_le_mul_left (amount b) more
        rw [same,Nat.pow_add] at fit
        unfold amount at fit triple
        omega
      · omega
    have gap := CNFDensity.gap n 3 rows bounded
    rw [models,fTwo,same,show b+5-3=b+2 by omega] at gap
    simp only [amount,Nat.pow_add] at gap
    omega

theorem exact_minima (b n : Nat) (rows : Formula (Fin n)) (bounded : ∀ row∈rows,row.length≤3)
    (models : count (evaluate .cnf rows)=amount b) :
    b+5≤n ∧ 3≤rows.length ∧ 6≤(rows.map List.length).sum ∧ 2≤ClauseCosts.width rows :=
  ⟨exact_variables b n rows bounded models,common_minima rows (Nat.two_pow_pos b) bounded models⟩

theorem strict_minima (b n f : Nat) (strict : 1<f)
    (rows : Formula (Fin n)) (bounded : ∀ row∈rows,row.length≤3)
    (models : count (evaluate .cnf rows)=amount b*f) :
    b+6≤n ∧ 3≤rows.length ∧ 6≤(rows.map List.length).sum ∧ 2≤ClauseCosts.width rows := by
  have fpos : 0<f := by omega
  have many : count (evaluate .cnf rows)=15*(2^b*f) := by
    simpa only [amount,Nat.mul_assoc] using models
  exact ⟨strict_variables b n f strict rows bounded models,
    common_minima rows (Nat.mul_pos (Nat.two_pow_pos b) fpos) bounded many⟩

end NPFormal.RankedFifteenBounds
