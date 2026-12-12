import RankedFifteenCNF
import CompleteWalkSAT
import NPFormal.OrdinaryPadding
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankedFifteenFrontier
open GadgetSubstitution CountCubes
open RankedFifteenBounds (amount)

theorem next_amount (b : Nat) : amount (b+1)=amount b*2 := by
  simp [amount,Nat.pow_succ,Nat.mul_assoc]

theorem raw_variables (b : Nat) : (RankedCNF.emit (amount b)).n=b+4 := by
  induction b with
  | zero => decide
  | succ b ih =>
    change (RankedCNF.emit (amount (b+1))).n=_
    rw [next_amount,(CompleteWalkSAT.strict_shape (amount b) (RankedFifteenBounds.positive b)).1,ih]

theorem raw_lengths (b : Nat) : (RankedCNF.emit (amount b)).clauses.map List.length=[4] := by
  induction b with
  | zero => decide
  | succ b ih =>
    change (RankedCNF.emit (amount (b+1))).clauses.map List.length=_
    rw [next_amount,(CompleteWalkSAT.strict_shape (amount b) (RankedFifteenBounds.positive b)).2,ih]

def vector (f : CNF) : List Nat :=
  [f.n,f.clauses.length,(f.clauses.map List.length).sum,ClauseCosts.width f.clauses]

theorem written_vector (n : Nat) (rows : Formula (Fin n)) :
    vector (FiniteCNF.formula n rows)=RankedFifteenCNF.vector rows := by
  simp [vector,FiniteCNF.formula,RankedFifteenCNF.vector,ClauseCosts.width,List.map_map,Function.comp_def]

theorem narrow_exact_vector (b : Nat) : vector (RankedFifteenCNF.exactTarget b).val=[b+5,3,6,2] :=
  (written_vector _ _).trans (RankedFifteenCNF.exact_vector b)

theorem narrow_strict_vector (b : Nat) : vector (RankedFifteenCNF.strictTarget b).val=[b+6,3,6,2] :=
  (written_vector _ _).trans (RankedFifteenCNF.strict_vector b)

theorem raw_vector (b : Nat) : vector (RankedCNF.emit (amount b))=[b+4,1,4,4] := by
  have size := congrArg List.length (raw_lengths b)
  simp only [List.length_map] at size
  simp only [vector,ClauseCosts.width,raw_variables,raw_lengths,size]
  rfl

theorem strict_raw_vector (b : Nat) : vector (RankedCNF.emit (amount b*2))=[b+5,1,4,4] := by
  rw [← next_amount,raw_vector]

private theorem width_four {A : Type} (rows : List (List A)) (wide : 4≤ClauseCosts.width rows) :
    1≤rows.length ∧ 4≤(rows.map List.length).sum := by
  by_cases none : ∀ row∈rows,row.length≤3
  · have contradiction := (ClauseCosts.width_le rows 3).mpr none
    omega
  · classical
    have existsWide : ∃ row ∈ rows, 4≤row.length := by
      apply Classical.byContradiction
      intro no
      exact none (fun row mem => by
        have h : ¬4≤row.length := fun long => no ⟨row,mem,long⟩
        omega)
    obtain ⟨row,member,big⟩ := existsWide
    have sumMember (ls : List Nat) (v : Nat) (found : v∈ls) : v≤ls.sum := by
      induction ls with
      | nil => simp at found
      | cons x xs ih =>
        rcases List.mem_cons.mp found with rfl | rest
        · simp
        · have bound := ih rest; simp only [List.sum_cons]; omega
    exact ⟨List.length_pos_of_mem member,Nat.le_trans big (sumMember _ _ (List.mem_map_of_mem member))⟩

/-- Every exact SAT target is weakly dominated in all four size coordinates
    by the one-clause width-four interval or the optimal three-binary tape. -/
theorem exact_frontier (b n : Nat) (rows : Formula (Fin n))
    (models : count (evaluate .cnf rows)=amount b) :
    (b+4≤n ∧ 1≤rows.length ∧ 4≤(rows.map List.length).sum ∧ 4≤ClauseCosts.width rows) ∨
    (b+5≤n ∧ 3≤rows.length ∧ 6≤(rows.map List.length).sum ∧ 2≤ClauseCosts.width rows) := by
  by_cases wide : 4≤ClauseCosts.width rows
  · have dims := RankedCNF.variable_minimum rows models
    rw [raw_variables] at dims
    have sizes := width_four rows wide
    exact Or.inl ⟨dims,sizes.1,sizes.2,wide⟩
  · have bounded := (ClauseCosts.width_le rows 3).mp (by omega)
    exact Or.inr (RankedFifteenBounds.exact_minima b n rows bounded models)

theorem strict_frontier (b n f : Nat) (strict : 1<f) (rows : Formula (Fin n))
    (models : count (evaluate .cnf rows)=amount b*f) :
    (b+5≤n ∧ 1≤rows.length ∧ 4≤(rows.map List.length).sum ∧ 4≤ClauseCosts.width rows) ∨
    (b+6≤n ∧ 3≤rows.length ∧ 6≤(rows.map List.length).sum ∧ 2≤ClauseCosts.width rows) := by
  by_cases wide : 4≤ClauseCosts.width rows
  · have dims := RankedCNF.tagged_variable_minimum rows (RankedFifteenBounds.positive b) strict models
    rw [raw_variables] at dims
    have sizes := width_four rows wide
    exact Or.inl ⟨dims,sizes.1,sizes.2,wide⟩
  · have bounded := (ClauseCosts.width_le rows 3).mp (by omega)
    exact Or.inr (RankedFifteenBounds.strict_minima b n f strict rows bounded models)

theorem count_of_equiv (target : CNF) (q : Nat) (code : WitnessEquiv (Fin q) (Solutions satProblem target)) :
    count (evaluate .cnf (OrdinaryPadding.rows target))=q := by
  have e := code.trans (OrdinaryPadding.rawWitnesses target)
  simpa only [finEnumeration,List.length_finRange] using
    PartitionCore.count_of_equiv (evaluate .cnf (OrdinaryPadding.rows target)) e (finEnumeration q)

theorem typed_exact_frontier (b : Nat) (target : CNF)
    (code : WitnessEquiv (Fin (amount b)) (Solutions satProblem target)) :
    (b+4≤target.n ∧ 1≤target.clauses.length ∧ 4≤(target.clauses.map List.length).sum ∧
      4≤ClauseCosts.width target.clauses) ∨
    (b+5≤target.n ∧ 3≤target.clauses.length ∧ 6≤(target.clauses.map List.length).sum ∧
      2≤ClauseCosts.width target.clauses) := by
  simpa [OrdinaryPadding.rows,ClauseCosts.width,List.map_map,Function.comp_def] using
    exact_frontier b target.n (OrdinaryPadding.rows target) (count_of_equiv target _ code)

theorem typed_strict_frontier (b f : Nat) (strict : 1<f) (target : CNF)
    (code : WitnessEquiv (Fin (amount b) × Fin f) (Solutions satProblem target)) :
    (b+5≤target.n ∧ 1≤target.clauses.length ∧ 4≤(target.clauses.map List.length).sum ∧
      4≤ClauseCosts.width target.clauses) ∨
    (b+6≤target.n ∧ 3≤target.clauses.length ∧ 6≤(target.clauses.map List.length).sum ∧
      2≤ClauseCosts.width target.clauses) := by
  have codec := ((WitnessEquiv.finProduct (amount b) f (by omega)).symm.trans code)
  simpa [OrdinaryPadding.rows,ClauseCosts.width,List.map_map,Function.comp_def] using
    strict_frontier b target.n f strict (OrdinaryPadding.rows target) (count_of_equiv target _ codec)

end NPFormal.RankedFifteenFrontier
