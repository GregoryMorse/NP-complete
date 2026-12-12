import NPFormal.TypedCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GuardedDecisionPrefix
open Complexity.SAT FlatCompiler

def active (a : Assignment) (row : Complexity.SAT.Clause) : Nat :=
  (row.map (evalLiteral a)).count true

theorem active_cons (a : Assignment) (l : Complexity.SAT.Literal) (r : Complexity.SAT.Clause) :
    active a (l::r) = (if evalLiteral a l then 1 else 0)+active a r := by
  cases h : evalLiteral a l <;> simp [active,h,Nat.add_comm]

theorem active_zero (a : Assignment) (r : Complexity.SAT.Clause) :
    active a r=0 → evalClause a r=false := by
  induction r with
  | nil => simp [evalClause]
  | cons l r ih =>
    rw [active_cons]
    change _ → (evalLiteral a l || evalClause a r)=false
    cases h : evalLiteral a l
    · simpa only [h,ite_false,Bool.false_eq_true,Nat.zero_add,Bool.false_or] using ih
    · simp [h]

/-- In a satisfied clause with at most one true occurrence, each chain bit
    records whether that occurrence was seen. Thus the two omitted
    implications at every split already follow from the short chain. -/
theorem row_strengthen (a : Assignment) (s : Nat) (r : Complexity.SAT.Clause)
    (guard : 3<r.length → active a r≤1)
    (sat : evalCNF a (DecisionPrefix.rows s r)=true) :
    evalCNF a (clause s r)=true := by
  match r with
  | [] => simp [DecisionPrefix.rows,evalCNF_cons,evalClause] at sat
  | [_] => simpa [DecisionPrefix.rows,clause] using sat
  | [_,_] => simpa [DecisionPrefix.rows,clause] using sat
  | [_,_,_] => simpa [DecisionPrefix.rows,clause] using sat
  | p::q::r::t::tail =>
    let rest := r::t::tail
    have few := guard (by simp)
    have parts : evalClause a [p,q,negative (positive s)]=true ∧
        evalCNF a (DecisionPrefix.rows (s+1) (positive s::rest))=true := by
      simpa only [DecisionPrefix.rows,evalCNF_cons,Bool.and_eq_true] using sat
    have through := DecisionPrefix.rows_sound a (s+1) (positive s::rest) parts.2
    have first : ((evalLiteral a p || evalLiteral a q) || !(a s)) = true := by
      simpa only [evalClause,List.any_cons,List.any_nil,eval_negative,eval_positive,Bool.or_false,
        Bool.or_assoc] using parts.1
    have reached : (a s || evalClause a rest) = true := by
      simpa only [evalClause,List.any_cons,eval_positive,rest] using through
    have oldCount : (if evalLiteral a p then 1 else 0)+(if evalLiteral a q then 1 else 0)+
        active a rest≤1 := by
      simpa only [active_cons a p,active_cons a q,rest,Nat.add_assoc] using few
    have empty (on : (evalLiteral a p || evalLiteral a q)=true) : active a rest=0 := by
      cases hp : evalLiteral a p <;> cases hq : evalLiteral a q <;> simp [hp,hq] at on oldCount <;> omega
    have bit : a s = (evalLiteral a p || evalLiteral a q) := by
      cases h : evalLiteral a p || evalLiteral a q
      · cases z : a s <;> simp [h,z] at first ⊢
      · simpa only [active_zero a rest (empty h),Bool.or_false] using reached
    have remaining : active a (positive s::rest)≤1 := by
      rw [active_cons,eval_positive,bit]
      cases hp : evalLiteral a p <;> cases hq : evalLiteral a q <;> simp [hp,hq] at oldCount ⊢ <;> omega
    have more := row_strengthen a (s+1) (positive s::rest) (fun _ => remaining) parts.2
    rw [clause]
    simp only [evalCNF_cons,Bool.and_eq_true]
    refine ⟨parts.1,?_,?_,more⟩
    all_goals cases hp : evalLiteral a p <;> cases hq : evalLiteral a q <;> simp [evalClause,bit,hp,hq]
termination_by r.length
decreasing_by simp only [rest,List.length_cons] <;> omega

theorem tape_strengthen (a : Assignment) (s : Nat) (cs : Complexity.SAT.CNF)
    (guard : ∀ c∈cs,3<c.length → active a c≤1)
    (sat : evalCNF a (DecisionPrefix.clauses s cs)=true) :
    evalCNF a (formula s cs)=true := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [DecisionPrefix.clauses,formula,evalCNF_append,Bool.and_eq_true] at sat ⊢
    exact ⟨row_strengthen a s c (guard c (by simp)) sat.1,
      ih (s+extra c) (fun r mem => guard r (List.mem_cons_of_mem _ mem)) sat.2⟩

def Guard (f : NPFormal.CNF) : Prop :=
  ∀ a : Assignment, evalCNF a (PalomarBridge.formula f)=true →
    ∀ c∈PalomarBridge.formula f,3<c.length → active a c≤1

def asExact (f : NPFormal.CNF) (guard : Guard f) :
    WitnessEquiv (Solutions satProblem f) (Solutions NumericRoutes.threeSatProblem (TypedCNF.decisionPrefix.map f)) :=
  (FlatCompiler.reduction.witnesses f).trans <|
    ((WitnessEquiv.refl (Fin (FlatCompiler.output f).1 → Bool)).restrict
      (fun a => evalCNF (PalomarBridge.extend a) (FlatCompiler.output f).2=true)
      (fun a => evalCNF (PalomarBridge.extend a) (DecisionPrefix.output f).2=true) (by
      intro a
      change evalCNF (PalomarBridge.extend a) (FlatCompiler.output f).2=true ↔
        evalCNF (PalomarBridge.extend a) (DecisionPrefix.output f).2=true
      constructor
      · intro sat
        exact List.all_eq_true.mpr (fun row mem =>
          List.all_eq_true.mp sat row (DecisionPrefix.clauses_subset _ _ row mem))
      · intro sat
        exact tape_strengthen _ _ _ (guard _ (DecisionPrefix.clauses_sound _ _ _ sat)) sat)).trans
      (TypedCNF.narrowWitnesses (DecisionPrefix.output f)
        (DecisionPrefix.parameters f).2.2.2.2 (DecisionPrefix.parameters f).2.2.2.1)

def reduction {P : Problem} (head : ParsimoniousReduction P satProblem)
    (guard : ∀ p : P.Instance,Guard (head.map p)) : ParsimoniousReduction P NumericRoutes.threeSatProblem where
  map p := TypedCNF.decisionPrefix.map (head.map p)
  witnesses p := (head.witnesses p).trans (asExact (head.map p) (guard p))

end NPFormal.GuardedDecisionPrefix
