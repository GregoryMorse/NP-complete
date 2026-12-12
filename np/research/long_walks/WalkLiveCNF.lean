import WalkClauseSemantics
import WalkOneHotCost
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkLiveCNF
open WalkPadding WalkWords WalkDomains WalkClauseRows GadgetSubstitution GuardedPrograms

def counter (narrow compact : Bool) (_ : Nat) : Bool := narrow || compact

def domains (g : WalkWords.Instance) (cyclic narrow compact : Bool) : PrefixClauses.Result (dimension g cyclic) :=
  VariableOneHot.sequence (counter narrow compact) (exactlyOneRows g cyclic)

def script (g : WalkWords.Instance) (cyclic narrow compact : Bool) (large : 2≤g.n) : PrefixClauses.Result (dimension g cyclic) :=
  let base := domains g cyclic narrow compact
  ⟨base.dimension,sourceConstraints base.script (assertions g cyclic large)⟩

def output (g : WalkWords.Instance) (cyclic narrow compact : Bool) (large : 2≤g.n) : CNF :=
  GuardedPrograms.output (script g cyclic narrow compact large).script

def Checks (g : WalkWords.Instance) (cyclic : Bool) (large : 2≤g.n) :=
  {w : View g cyclic // evaluate .cnf (assertions g cyclic large) w.val=true}

def independent (g : WalkWords.Instance) (cyclic : Bool) :
    WitnessEquiv (NestedPad g cyclic) {w : StructuralWord g cyclic // NoGap w.val ∧ PaddedRules g cyclic w.val} where
  encode w := ⟨⟨w.val.val,w.val.property.2⟩,w.val.property.1,w.property⟩
  decode w := ⟨⟨w.val.val,w.property.1,w.val.property⟩,w.property.2⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

theorem valid (g : WalkWords.Instance) (cyclic narrow compact : Bool) (large : 2≤g.n) (w : Fin (dimension g cyclic) → Bool) :
    GuardedPrograms.valid (script g cyclic narrow compact large).script w=true ↔
      (∀ i : Fin g.n,PermutationMatrix.ExactlyOne (fun j => w (OneHotTables.position (table g cyclic) i j))) ∧
      evaluate .cnf (assertions g cyclic large) w=true := by
  rw [script,sourceConstraints_valid,Bool.and_eq_true,domains,VariableOneHot.valid_eq,onehot]

def flatten (g : WalkWords.Instance) (cyclic narrow compact : Bool) (large : 2≤g.n) :
    WitnessEquiv (Checks g cyclic large) {w : Fin (dimension g cyclic) → Bool //
      GuardedPrograms.valid (script g cyclic narrow compact large).script w=true} where
  encode a := ⟨a.val.val,(valid g cyclic narrow compact large a.val.val).mpr ⟨a.val.property,a.property⟩⟩
  decode a :=
    let ok := (valid g cyclic narrow compact large a.val).mp a.property
    ⟨⟨a.val,ok.1⟩,ok.2⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def codec (g : WalkWords.Instance) (cyclic narrow compact : Bool) (large : 2≤g.n) (fits : minimum g cyclic≤g.n) :
    WitnessEquiv (Solutions (boundedProblem cyclic) g) (Solutions satProblem (output g cyclic narrow compact large)) :=
  (padded g cyclic fits).trans ((independent g cyclic).trans
    (((bits g cyclic).restrict _ _ (fun w => (WalkClauseSemantics.check g cyclic large fits w).symm)).trans
      ((flatten g cyclic narrow compact large).trans (MemoizedPrograms.cachedWitnesses _))))

structure Live (cyclic : Bool) where
  graph : WalkWords.Instance
  order : 2≤graph.n
  fits : minimum graph cyclic≤graph.n

def liveProblem (cyclic : Bool) : Problem where
  Instance := Live cyclic
  Witness g := (boundedProblem cyclic).Witness g.graph
  valid g w := (boundedProblem cyclic).valid g.graph w

def reduction (cyclic narrow compact : Bool) : ParsimoniousReduction (liveProblem cyclic) satProblem where
  map g := output g.graph cyclic narrow compact g.order
  witnesses g := codec g.graph cyclic narrow compact g.order g.fits

theorem clause_tape (g : WalkWords.Instance) (cyclic narrow compact : Bool) (large : 2≤g.n) :
    let base := domains g cyclic narrow compact
    ((output g cyclic narrow compact large).clauses.map List.length)=
      (rows base.script).map List.length++(assertions g cyclic large).map List.length := by
  simp [output,GuardedPrograms.output,FiniteCNF.formula,script,sourceConstraints,rows,
    substitute,List.map_append,List.map_map,Function.comp_def]

theorem literal_sizes (g : WalkWords.Instance) (cyclic narrow compact : Bool) (large : 2≤g.n) :
    let base := VariableOneHot.totalCost (counter narrow compact) ((exactlyOneRows g cyclic).map List.length)
    let rest := assertions g cyclic large
    let target := output g cyclic narrow compact large
    target.n=dimension g cyclic+base.helpers ∧ target.clauses.length=base.clauses+rest.length ∧
      (target.clauses.map List.length).sum=base.occurrences+(rest.map List.length).sum := by
  have size := VariableOneHot.sequence_cost (counter narrow compact) (exactlyOneRows g cyclic)
  have lens := clause_tape g cyclic narrow compact large
  have count := congrArg List.length lens
  have mass := congrArg List.sum lens
  simp only [List.length_map,List.length_append,domains] at count
  simp only [List.sum_append,domains] at mass
  exact ⟨size.1,count.trans (congrArg (· + (assertions g cyclic large).length) size.2.1),
    mass.trans (congrArg (· + ((assertions g cyclic large).map List.length).sum) size.2.2.1)⟩

end NPFormal.WalkLiveCNF
