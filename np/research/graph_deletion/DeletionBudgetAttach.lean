import DeletionUnaryBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionBudgetAttach
open TightCoverBudget GadgetSubstitution GuardedPrograms

abbrev Groups (n : Nat) := List (List (Fin n))

def rows {n : Nat} (g : Groups n) : Formula (Fin n) :=
  g.map (List.map (fun i => ⟨i,true⟩))

def hits {n : Nat} (g : Groups n) (w : Fin n → Bool) : Prop :=
  ∀ b∈g,b.any w=true

theorem rows_truth {n : Nat} (g : Groups n) (w : Fin n → Bool) :
    evaluate .cnf (rows g) w=true ↔ hits g w := by
  simp only [rows,hits,evaluate,rowTruth,List.all_map,List.all_eq_true,List.map_map,Function.comp_def,
    Signed.eval,ite_true,List.any_map,id_eq]

def exposed {n : Nat} (g : Groups n) (k : Nat) :=
  {w : Fin n → Bool // selectedCount w≤k ∧ hits g w}

def direct {n : Nat} (g : Groups n) (k : Nat) : CNF :=
  let left : List (List (Literal n)) := (DeletionDirectBudget.output n k).clauses
  let right : List (List (Literal n)) := (FiniteCNF.formula n (rows g)).clauses
  ⟨n,left++right⟩

theorem direct_valid {n : Nat} (g : Groups n) (k : Nat) (w : Fin n → Bool) :
    (direct g k).Satisfied w ↔ selectedCount w≤k ∧ hits g w := by
  let budget := DeletionDirectBudget.output n k
  let shape := FiniteCNF.formula n (rows g)
  have budgetOK := PalomarBridge.satisfied_iff_all budget w
  have graphOK := PalomarBridge.satisfied_iff_all shape w
  have all := PalomarBridge.satisfied_iff_all (direct g k) w
  let left : List (List (Literal n)) := budget.clauses
  let right : List (List (Literal n)) := shape.clauses
  change _ ↔ (left ++ right).all (fun c => c.any (fun l => l.eval w))=true at all
  change _ ↔ left.all (fun c => c.any (fun l => l.eval w))=true at budgetOK
  change _ ↔ right.all (fun c => c.any (fun l => l.eval w))=true at graphOK
  rw [all,List.all_append,Bool.and_eq_true,←budgetOK,←graphOK]
  have first := DeletionDirectBudget.valid n k w
  have second := (FiniteCNF.formula_semantics n (rows g) w).trans (rows_truth g w)
  exact and_congr first second

def directWitnesses {n : Nat} (g : Groups n) (k : Nat) :
    WitnessEquiv (exposed g k) (Solutions satProblem (direct g k)) :=
  (WitnessEquiv.refl _).restrict _ _ (fun w => (direct_valid g k w).symm)

def unaryScript {n : Nat} (g : Groups n) (k : Nat) : Script n (DeletionUnaryBudget.compile n k).N :=
  sourceConstraints (DeletionUnaryBudget.compile n k).script (rows g)

def unary {n : Nat} (g : Groups n) (k : Nat) : CNF := output (unaryScript g k)

theorem unary_valid {n : Nat} (g : Groups n) (k : Nat) (w : Fin n → Bool) :
    valid (unaryScript g k) w=true ↔ selectedCount w≤k ∧ hits g w := by
  rw [unaryScript,sourceConstraints_valid,Bool.and_eq_true]
  exact and_congr (DeletionUnaryBudget.valid n k w) (rows_truth g w)

def unaryWitnesses {n : Nat} (g : Groups n) (k : Nat) :
    WitnessEquiv (exposed g k) (Solutions satProblem (unary g k)) :=
  ((WitnessEquiv.refl _).restrict _ _ (fun w => (unary_valid g k w).symm)).trans
    (MemoizedPrograms.cachedWitnesses (unaryScript g k))

def narrowed {W : Type} {f : CNF} (base : WitnessEquiv W (Solutions satProblem f)) :
    WitnessEquiv W (Solutions NumericRoutes.threeSatProblem (TypedCNF.exactPrefix.map f)) :=
  base.trans (TypedCNF.exactPrefix.witnesses f)

end NPFormal.DeletionBudgetAttach
