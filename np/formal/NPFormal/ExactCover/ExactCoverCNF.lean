import NPFormal.CSP.VariableOneHot
import NPFormal.ExactCover.IndexedExactCover
import NPFormal.CSP.OneHotBounds
import NPFormal.Numeric.NumericRoutes
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ExactCoverCNF
open GadgetSubstitution GuardedPrograms IndexedExactCover

inductive Mode where
  | auto | direct | counter
  deriving DecidableEq

def useCounter (three : Bool) (mode : Mode) (d : Nat) : Bool :=
  three || match mode with
    | .auto => decide (7≤d)
    | .direct => false
    | .counter => true

def incidence (p : Instance) (e : Fin p.elements) : List (Fin p.rows) :=
  (List.finRange p.rows).filter (p.has · e)

def literals (p : Instance) (e : Fin p.elements) : List (Signed (Fin p.rows)) :=
  (incidence p e).map (fun r => ⟨r,true⟩)

def columns (p : Instance) : List (List (Signed (Fin p.rows))) :=
  (List.finRange p.elements).map (literals p)

def frequencies (p : Instance) : List Nat :=
  (List.finRange p.elements).map (fun e => (incidence p e).length)

theorem column_count (p : Instance) (e : Fin p.elements) (w : Fin p.rows → Bool) :
    ((literals p e).map (fun l => l.eval w)).count true=hits p w e := by
  unfold literals incidence hits
  simp only [List.count_eq_length_filter,List.map_map,List.filter_map,List.length_map,Function.comp_def]
  rw [List.filter_filter]
  apply congrArg List.length
  apply List.filter_congr
  intro r _
  cases h : p.has r e <;> cases b : w r <;> simp [Signed.eval,IndexedExactCover.column,h,b]

theorem column_shape (p : Instance) : (columns p).map List.length=frequencies p := by
  simp [columns,frequencies,literals,List.map_map,Function.comp_def]

def plan (three : Bool) (mode : Mode) (p : Instance) : PrefixClauses.Result p.rows :=
  VariableOneHot.sequence (useCounter three mode) (columns p)

theorem valid_iff (three : Bool) (mode : Mode) (p : Instance) (w : Fin p.rows → Bool) :
    IndexedExactCover.valid p w ↔ GuardedPrograms.valid (plan three mode p).script w=true := by
  rw [plan,VariableOneHot.valid_eq]
  simp only [columns,List.all_map,List.all_eq_true,Function.comp_def,OneHotPrograms.good,
    column_count,decide_eq_true_eq,List.mem_finRange,true_implies,IndexedExactCover.valid]

def output (three : Bool) (mode : Mode) (p : Instance) : CNF :=
  GuardedPrograms.output (plan three mode p).script

def witnesses (three : Bool) (mode : Mode) (p : Instance) :
    WitnessEquiv (Solutions IndexedExactCover.problem p) (Solutions satProblem (output three mode p)) :=
  ((WitnessEquiv.refl (Fin p.rows → Bool)).restrict _ _ (valid_iff three mode p)).trans
    (MemoizedPrograms.cachedWitnesses (plan three mode p).script)

def sat (mode : Mode) : ParsimoniousReduction IndexedExactCover.problem satProblem :=
  ⟨output false mode,witnesses false mode⟩

def expected (three : Bool) (mode : Mode) (p : Instance) : VariableOneHot.Cost :=
  VariableOneHot.totalCost (useCounter three mode) (frequencies p)

theorem emitted (three : Bool) (mode : Mode) (p : Instance) :
    let q := output three mode p
    let c := expected three mode p
    q.n=p.rows+c.helpers ∧ q.clauses.length=c.clauses ∧
      (q.clauses.map List.length).sum=c.occurrences ∧ ClauseCosts.width q.clauses=c.width := by
  have sizes := VariableOneHot.sequence_cost (useCounter three mode) (columns p)
  rw [column_shape] at sizes
  simpa [output,GuardedPrograms.output,FiniteCNF.formula,ClauseCosts.width,List.map_map,
    Function.comp_def,VariableOneHot.HasCost,plan,expected] using sizes

theorem total_width (mode : Mode) (ds : List Nat) :
    (VariableOneHot.totalCost (useCounter true mode) ds).width≤3 := by
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d rest ih =>
    change max (min 3 d) (VariableOneHot.totalCost (useCounter true mode) rest).width≤3
    exact Nat.max_le.mpr ⟨Nat.min_le_left _ _,ih⟩

theorem narrow (mode : Mode) (p : Instance) : ∀ c∈(output true mode p).clauses,c.length≤3 := by
  apply (ClauseCosts.width_le _ _).mp
  rw [(emitted true mode p).2.2.2]
  exact total_width mode (frequencies p)

def three (mode : Mode) : ParsimoniousReduction IndexedExactCover.problem NumericRoutes.threeSatProblem where
  map p := ⟨output true mode p,narrow mode p⟩
  witnesses p := witnesses true mode p

theorem width_three_modes (mode other : Mode) (p : Instance) : output true mode p=output true other p := rfl

/-- The helper-free local SAT block attains the bounds for arbitrary clauses
    over its retained coordinates. -/
theorem raw_minimum {d : Nat} (candidate : Formula (Fin d)) (exact : OneHotBounds.Compiles candidate) :
    let c := VariableOneHot.blockCost (fun _ => false) d
    c.clauses≤candidate.length ∧ c.occurrences≤(candidate.map List.length).sum :=
  OneHotBounds.lower_bounds candidate exact

theorem two_pair_count (d : Nat) : 2*(d*(d-1)/2)=d*(d-1) := by
  simpa only [FinitePairCounts.pairs_length] using FinitePairCounts.pairs_double d

private theorem raw_literal_count (d : Nat) : d+2*(d*(d-1)/2)=d*d := by
  rw [two_pair_count]
  cases d with
  | zero => rfl
  | succ d =>
    rw [Nat.succ_sub_one,Nat.mul_succ]
    omega

private theorem quadratic_gap (k : Nat) : (6+k)*(6+k)+18=9*(6+k)+k*(k+3) := by
  simp only [Nat.mul_add,Nat.add_mul]
  omega

/-- For raw SAT the cutoff minimizes both clauses and occurrences among the
    direct and terminal encodings; the final equality specifies the tie-break. -/
theorem auto_local_counts (d : Nat) :
    let raw := VariableOneHot.blockCost (fun _ => false) d
    let terminal := VariableOneHot.blockCost (fun _ => true) d
    let chosen := VariableOneHot.blockCost (useCounter false .auto) d
    chosen.clauses=min raw.clauses terminal.clauses ∧
      chosen.occurrences=min raw.occurrences terminal.occurrences ∧
      (raw.occurrences=terminal.occurrences → chosen.helpers=0) := by
  by_cases large : 7≤d
  · let k := d-6
    have same : 6+k=d := by dsimp [k]; omega
    have positive : 0<k*(k+3) := Nat.mul_pos (by dsimp [k]; omega) (by omega)
    have gap := quadratic_gap k
    rw [same] at gap
    have lits := raw_literal_count d
    have small : ¬ d≤3 := by omega
    have c : 4*d-8≤1+d*(d-1)/2 := by omega
    have l : 9*d-18<d+2*(d*(d-1)/2) := by omega
    simp [useCounter,large,VariableOneHot.blockCost,OneHotPrograms.clauses,
      OneHotPrograms.occurrences,small,Nat.min_eq_right c,Nat.min_eq_right (Nat.le_of_lt l),Nat.ne_of_gt l]
  · have tiny : d=0 ∨ d=1 ∨ d=2 ∨ d=3 ∨ d=4 ∨ d=5 ∨ d=6 := by omega
    rcases tiny with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem auto_total_counts (ds : List Nat) (counter : Nat → Bool) :
    let chosen := VariableOneHot.totalCost (useCounter false .auto) ds
    let contender := VariableOneHot.totalCost counter ds
    chosen.clauses≤contender.clauses ∧ chosen.occurrences≤contender.occurrences := by
  induction ds with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons d rest ih =>
    have opt := auto_local_counts d
    let raw := VariableOneHot.blockCost (fun _ => false) d
    let terminal := VariableOneHot.blockCost (fun _ => true) d
    let localBest := VariableOneHot.blockCost (useCounter false .auto) d
    let localOther := VariableOneHot.blockCost counter d
    have bound : localBest.clauses≤localOther.clauses ∧ localBest.occurrences≤localOther.occurrences := by
      change localBest.clauses=min raw.clauses terminal.clauses ∧
        localBest.occurrences=min raw.occurrences terminal.occurrences ∧ _ at opt
      have pick : localOther=if counter d then terminal else raw := rfl
      rw [pick,opt.1,opt.2.1]
      split
      · exact ⟨Nat.min_le_right _ _,Nat.min_le_right _ _⟩
      · exact ⟨Nat.min_le_left _ _,Nat.min_le_left _ _⟩
    exact ⟨Nat.add_le_add bound.1 ih.1,Nat.add_le_add bound.2 ih.2⟩

end NPFormal.ExactCoverCNF
