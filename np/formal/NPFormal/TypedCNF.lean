import NPFormal.DecisionPrefix
import NPFormal.Numeric.NumericRoutes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TypedCNF

def row (n : Nat) (source : Complexity.SAT.Clause) (bounded : ∀ l∈source,l.var<n) :
    List (Literal n) :=
  source.pmap (fun l bound => ⟨⟨l.var,bound⟩,l.positive⟩) bounded

theorem row_round_trip (n : Nat) (source : Complexity.SAT.Clause) (bounded : ∀ l∈source,l.var<n) :
    (row n source bounded).map PalomarBridge.literal=source := by
  induction source with
  | nil => rfl
  | cons first tail ih =>
    simp only [row,List.pmap_cons,List.map_cons,PalomarBridge.literal] at *
    rw [ih]

def input (p : Nat × Complexity.SAT.CNF) (bounded : FlatCompiler.Below p.1 p.2) : CNF :=
  ⟨p.1,p.2.pmap (row p.1) bounded⟩

private theorem mapRows (n : Nat) (rows : Complexity.SAT.CNF)
    (bounded : ∀ c∈rows,∀ l∈c,l.var<n) :
    (rows.pmap (row n) bounded).map (List.map PalomarBridge.literal)=rows := by
  induction rows with
  | nil => rfl
  | cons first tail ih =>
    simp only [List.pmap_cons,List.map_cons,row_round_trip]
    exact congrArg (first :: ·) (ih (fun row found => bounded row (List.mem_cons_of_mem _ found)))

theorem formula_round_trip (n : Nat) (rows : Complexity.SAT.CNF) (bounded : FlatCompiler.Below n rows) :
    PalomarBridge.formula (input (n,rows) bounded)=rows := mapRows n rows bounded

theorem shape (p : Nat × Complexity.SAT.CNF) (bounded : FlatCompiler.Below p.1 p.2) :
    (input p bounded).n=p.1 ∧ (input p bounded).clauses.length=p.2.length ∧
      (input p bounded).clauses.map List.length=p.2.map List.length := by
  have rows : PalomarBridge.formula (input p bounded)=p.2 := formula_round_trip p.1 p.2 bounded
  refine ⟨rfl,?_,?_⟩
  · simpa only [PalomarBridge.formula,List.length_map] using congrArg List.length rows
  · simpa only [PalomarBridge.formula,List.map_map,Function.comp_def,List.length_map] using
      congrArg (List.map List.length) rows

theorem accepted (p : Nat × Complexity.SAT.CNF) (bounded : FlatCompiler.Below p.1 p.2)
    (a : Fin p.1 → Bool) :
    (input p bounded).Satisfied a ↔ Complexity.SAT.evalCNF (PalomarBridge.extend a) p.2=true := by
  have source := PalomarBridge.eval_iff (input p bounded) (PalomarBridge.extend a)
  rw [formula_round_trip] at source
  change Complexity.SAT.evalCNF (PalomarBridge.extend a) p.2=true ↔
    (input p bounded).Satisfied (PalomarBridge.restrict p.1 (PalomarBridge.extend a)) at source
  rw [PalomarBridge.restrict_extend] at source
  exact source.symm

def witnesses (p : Nat × Complexity.SAT.CNF) (bounded : FlatCompiler.Below p.1 p.2) :
    WitnessEquiv (Solutions FlatCompiler.flatProblem p) (Solutions satProblem (input p bounded)) :=
  (WitnessEquiv.refl (Fin p.1 → Bool)).restrict _ _ (fun a => (accepted p bounded a).symm)

theorem width_bound (p : Nat × Complexity.SAT.CNF) (bounded : FlatCompiler.Below p.1 p.2)
    (narrow : ∀ c∈p.2,c.length≤3) :
    ∀ c∈(input p bounded).clauses,c.length≤3 := by
  intro row member
  have found : row.map PalomarBridge.literal∈PalomarBridge.formula (input p bounded) :=
    List.mem_map.mpr ⟨row,member,rfl⟩
  rw [formula_round_trip] at found
  simpa only [List.length_map] using narrow _ found

def narrow (p : Nat × Complexity.SAT.CNF) (bounded : FlatCompiler.Below p.1 p.2)
    (width : ∀ c∈p.2,c.length≤3) : NumericRoutes.threeSatProblem.Instance :=
  ⟨input p bounded,width_bound p bounded width⟩

def narrowWitnesses (p : Nat × Complexity.SAT.CNF) (bounded : FlatCompiler.Below p.1 p.2)
    (width : ∀ c∈p.2,c.length≤3) :
    WitnessEquiv (Solutions FlatCompiler.flatProblem p)
      (Solutions NumericRoutes.threeSatProblem (narrow p bounded width)) :=
  witnesses p bounded

def exactPrefix : ParsimoniousReduction satProblem NumericRoutes.threeSatProblem where
  map f := narrow (FlatCompiler.output f)
    (FlatCompiler.output_parameters f).2.2.2.2 (FlatCompiler.output_parameters f).2.2.2.1
  witnesses f := (FlatCompiler.reduction.witnesses f).trans (narrowWitnesses _ _ _)

def decisionPrefix : DecisionReduction satProblem NumericRoutes.threeSatProblem where
  map f := narrow (DecisionPrefix.output f)
    (DecisionPrefix.parameters f).2.2.2.2 (DecisionPrefix.parameters f).2.2.2.1
  correct f := (DecisionPrefix.reduction.correct f).trans
    ⟨fun ⟨w⟩ => ⟨(narrowWitnesses _ _ _).encode w⟩,
      fun ⟨w⟩ => ⟨(narrowWitnesses _ _ _).decode w⟩⟩

theorem decision_section (f : CNF) (source : Solutions satProblem f) :
    DecisionPrefix.decode f (DecisionPrefix.encode f source)=source := by
  apply Subtype.ext
  exact FlatCompiler.decode_encode f source.val

def inclusion : ParsimoniousReduction NumericRoutes.threeSatProblem satProblem where
  map := Subtype.val
  witnesses f := WitnessEquiv.refl (Solutions satProblem f.val)

theorem exact_shape (f : CNF) :
    let out := (exactPrefix.map f).val
    let cs := PalomarBridge.formula f
    out.n=f.n+FlatCompiler.auxiliaries cs ∧ out.clauses.length=cs.length+3*FlatCompiler.auxiliaries cs ∧
      (out.clauses.map List.length).sum=FlatCompiler.literals cs+6*FlatCompiler.auxiliaries cs := by
  have counts := FlatCompiler.output_parameters f
  have actual := shape (FlatCompiler.output f) counts.2.2.2.2
  exact ⟨actual.1.trans counts.1,actual.2.1.trans counts.2.1,
    (congrArg List.sum actual.2.2).trans counts.2.2.1⟩

theorem decision_shape (f : CNF) :
    let out := (decisionPrefix.map f).val
    let cs := PalomarBridge.formula f
    out.n=f.n+FlatCompiler.auxiliaries cs ∧ out.clauses.length=cs.length+FlatCompiler.auxiliaries cs ∧
      (out.clauses.map List.length).sum=FlatCompiler.literals cs+2*FlatCompiler.auxiliaries cs := by
  have counts := DecisionPrefix.parameters f
  have actual := shape (DecisionPrefix.output f) counts.2.2.2.2
  exact ⟨actual.1.trans counts.1,actual.2.1.trans counts.2.1,
    (congrArg List.sum actual.2.2).trans counts.2.2.1⟩

end NPFormal.TypedCNF
