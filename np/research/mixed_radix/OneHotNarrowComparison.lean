import OneHotPrefixGuards
import OneHotPrefixCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotNarrowComparison
open GadgetSubstitution
open GuardedPrograms (rows sourceConstraints output)
open VariableOneHot (Cost)
open OneHotPrefixCosts (extra lost totals tape_gap thin_sizes)
open ClauseCosts (width)

theorem row_peak (start : Nat) (r : Complexity.SAT.Clause) :
    width (DecisionPrefix.rows start r)=min 3 r.length := by
  match r with
  | [] => simp [DecisionPrefix.rows,width]
  | [_] => simp [DecisionPrefix.rows,width]
  | [_,_] => simp [DecisionPrefix.rows,width]
  | [_,_,_] => simp [DecisionPrefix.rows,width]
  | a::b::c::d::rest =>
    have cap : width (DecisionPrefix.rows start (a::b::c::d::rest))≤3 :=
      (ClauseCosts.width_le _ _).mpr (fun r mem =>
        (FlatCompiler.clause_sizes start _).1 r (DecisionPrefix.rows_subset _ _ r mem))
    have emits : [a,b,FlatCompiler.negative (FlatCompiler.positive start)] ∈
        DecisionPrefix.rows start (a::b::c::d::rest) := by rw [DecisionPrefix.rows]; simp
    have low := (ClauseCosts.width_le _ _).mp (Nat.le_refl _) _ emits
    simp only [List.length_cons,List.length_nil] at low ⊢
    omega

theorem clip_peak (start : Nat) (rs : Complexity.SAT.CNF) :
    width (DecisionPrefix.clauses start rs)=min 3 (width rs) := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    rw [DecisionPrefix.clauses,ClauseCosts.width_append,row_peak,ih]
    change max (min 3 r.length) (min 3 (width rs))=min 3 (max r.length (width rs))
    omega

theorem target_width (f : CNF) :
    width (TypedCNF.decisionPrefix.map f).val.clauses=min 3 (width f.clauses) := by
  have dims := (TypedCNF.shape (DecisionPrefix.output f) (DecisionPrefix.parameters f).2.2.2.2).2.2
  change ((TypedCNF.decisionPrefix.map f).val.clauses.map List.length)=_ at dims
  unfold width
  rw [dims]
  have unfoldRows : (DecisionPrefix.output f).2 = DecisionPrefix.clauses f.n (PalomarBridge.formula f) := rfl
  rw [unfoldRows]
  have lengths : (PalomarBridge.formula f).map List.length=f.clauses.map List.length := by
    simp [PalomarBridge.formula,List.map_map,Function.comp_def]
  change width (DecisionPrefix.clauses f.n (PalomarBridge.formula f))=_
  rw [clip_peak]
  exact congrArg (fun l : List Nat => min 3 (l.foldr Nat.max 0)) lengths

def ofTape (f : CNF) : Cost :=
  ⟨f.n,f.clauses.length,(f.clauses.map List.length).sum,width f.clauses⟩

def asserted {n : Nat} (tests : Formula (Fin n)) : Cost :=
  ⟨0,tests.length,(tests.map List.length).sum,width tests⟩

def script {n : Nat} (policy : Nat → Bool) (inputs tests : Formula (Fin n)) :
    PrefixClauses.Result n :=
  let base := VariableOneHot.sequence policy inputs
  ⟨base.dimension,sourceConstraints base.script tests⟩

def cnf {n : Nat} (policy : Nat → Bool) (inputs tests : Formula (Fin n)) : CNF :=
  output (script policy inputs tests).script

theorem local_sizes {n : Nat} (policy : Nat → Bool) (inputs tests : Formula (Fin n)) :
    ofTape (cnf policy inputs tests)=
      (⟨n,0,0,0⟩ : Cost).add ((VariableOneHot.totalCost policy (inputs.map List.length)).add (asserted tests)) := by
  let base := VariableOneHot.sequence policy inputs
  let cost := VariableOneHot.totalCost policy (inputs.map List.length)
  have ⟨a,b,c,k⟩ := VariableOneHot.sequence_cost policy inputs
  have lens : (cnf policy inputs tests).clauses.map List.length =
      (rows base.script).map List.length++tests.map List.length := by
    simp [cnf,script,output,FiniteCNF.formula,sourceConstraints,rows,substitute,List.map_append,
      List.map_map,Function.comp_def,base]
  have count := congrArg List.length lens
  have lits := congrArg List.sum lens
  have maxWidth := congrArg (List.foldr Nat.max 0) lens
  simp only [List.length_map,List.length_append] at count
  simp only [List.sum_append] at lits
  simp only [List.foldr_append] at maxWidth
  rw [ClauseCosts.foldr_max ((rows base.script).map List.length)] at maxWidth
  change width (cnf policy inputs tests).clauses=max (width (rows base.script)) (width tests) at maxWidth
  change (cnf policy inputs tests).n=n+cost.helpers at a
  change (rows base.script).length=cost.clauses at b
  change ((rows base.script).map List.length).sum=cost.occurrences at c
  change width (rows base.script)=cost.width at k
  rw [b] at count
  rw [c] at lits
  rw [k] at maxWidth
  change (⟨_,_,_,_⟩ : Cost)=⟨_,_,_,_⟩
  simp only [Cost.mk.injEq,Cost.add,asserted,a,count,lits,maxWidth,Nat.add_zero,Nat.zero_add,Nat.zero_max,cost,
    true_and]

theorem clip_totals (sizes : List Nat) :
    (totals WalkOneHotCost.compact sizes).width=min 3 (totals WalkOneHotCost.raw sizes).width := by
  induction sizes with
  | nil => rfl
  | cons d ds ih =>
    change max (min 3 d) (totals WalkOneHotCost.compact ds).width =
      min 3 (max d (totals WalkOneHotCost.raw ds).width)
    rw [ih]
    omega

theorem raw_group_excess {n : Nat} (entries : List (Signed (Fin n))) :
    ((TerminalOneHot.directRows entries).map (fun c => extra c.length)).sum=extra entries.length := by
  have lengths := TerminalOneHot.raw_lengths entries
  change (TerminalOneHot.directRows entries).map List.length=_ at lengths
  change ((TerminalOneHot.directRows entries).map (extra ∘ List.length)).sum=_
  rw [← List.map_map,lengths]
  simp [extra,List.map_replicate,List.sum_replicate_nat]

theorem head_excess {n : Nat} (inputs : Formula (Fin n)) :
    ((inputs.flatMap TerminalOneHot.directRows).map (fun c => extra c.length)).sum =
      (inputs.map (fun c => extra c.length)).sum := by
  induction inputs with
  | nil => rfl
  | cons row rest ih =>
    simp only [List.flatMap_cons,List.map_append,List.sum_append,raw_group_excess,ih,List.map_cons,List.sum_cons]

theorem actual_excess {n : Nat} (inputs checks : Formula (Fin n))
    (short : ∀ c∈checks,c.length≤3) :
    FlatCompiler.auxiliaries (PalomarBridge.formula (cnf (fun _ => false) inputs checks)) =
      ((inputs.map List.length).map extra).sum := by
  change FlatCompiler.auxiliaries (PalomarBridge.formula
    (output (sourceConstraints (VariableOneHot.sequence (fun _ => false) inputs).script checks)))=_
  rw [OneHotPrefixGuards.raw_tape]
  have zeros : (checks.map (fun c => extra c.length)).sum=0 := by
    have same : checks.map (fun c => extra c.length)=checks.map (fun _ => 0) :=
      List.map_congr_left (fun r mem => Nat.sub_eq_zero_of_le (short r mem))
    rw [same]
    rw [List.map_const',List.sum_replicate_nat]
    rfl
  simp only [FlatCompiler.auxiliaries,PalomarBridge.formula,FiniteCNF.formula,List.map_map,
    Function.comp_def,FlatCompiler.extra,List.length_map,List.map_append,List.sum_append]
  change ((List.map (fun x => extra x.length) (inputs.flatMap TerminalOneHot.directRows)).sum +
    (checks.map (fun x => extra x.length)).sum)=_
  rw [zeros,Nat.add_zero,head_excess]

theorem front_gap {n : Nat} (inputs checks : Formula (Fin n))
    (short : ∀ c∈checks,c.length≤3) :
    let c := ofTape (cnf (fun _ => true) inputs checks)
    let t := ofTape (TypedCNF.decisionPrefix.map (cnf (fun _ => false) inputs checks)).val
    let g := ((inputs.map List.length).map lost).sum
    t.helpers=c.helpers ∧ t.clauses=c.clauses+g ∧
      t.occurrences=c.occurrences+2*g ∧ t.width=c.width := by
  let sizes := inputs.map List.length
  let f := cnf (fun _ => false) inputs checks
  let r := ofTape f
  let c := ofTape (cnf (fun _ => true) inputs checks)
  let t := ofTape (TypedCNF.decisionPrefix.map f).val
  let a := asserted checks
  let g := (sizes.map lost).sum
  let h := (sizes.map extra).sum
  have compact := local_sizes (fun _ => true) inputs checks
  have raw := local_sizes (fun _ => false) inputs checks
  change c=(⟨n,0,0,0⟩ : Cost).add ((totals WalkOneHotCost.compact sizes).add a) at compact
  change r=(⟨n,0,0,0⟩ : Cost).add ((totals WalkOneHotCost.raw sizes).add a) at raw
  have thin := TypedCNF.decision_shape f
  have size : FlatCompiler.auxiliaries (PalomarBridge.formula f)=h := actual_excess inputs checks short
  have nt : t.helpers=r.helpers+h := by
    exact thin.1.trans (congrArg (f.n + ·) size)
  have mt : t.clauses=r.clauses+h := by
    have same := thin.2.1
    rw [size] at same
    simpa only [t,r,ofTape,PalomarBridge.formula,List.length_map] using same
  have lt : t.occurrences=r.occurrences+2*h := by
    have same := thin.2.2
    rw [size] at same
    simpa only [t,r,ofTape,FlatCompiler.literals,PalomarBridge.formula,List.map_map,Function.comp_def,
      List.length_map] using same
  have kt : t.width=min 3 r.width := target_width f
  have bound : a.width≤3 := (ClauseCosts.width_le _ _).mpr short
  have ⟨nv,mv,lv,_⟩ := tape_gap sizes
  have ⟨nh,mh,lh⟩ := thin_sizes sizes
  have kw := clip_totals sizes
  have zero (ds : List Nat) : (totals WalkOneHotCost.raw ds).helpers=0 := by
    induction ds with
    | nil => rfl
    | cons d rest ih =>
      change 0+(totals WalkOneHotCost.raw rest).helpers=0
      simpa only [Nat.zero_add] using ih
  change t.helpers=c.helpers ∧ t.clauses=c.clauses+g ∧
    t.occurrences=c.occurrences+2*g ∧ t.width=c.width
  have rh := congrArg Cost.helpers raw
  have rm := congrArg Cost.clauses raw
  have rl := congrArg Cost.occurrences raw
  have rk := congrArg Cost.width raw
  have ch := congrArg Cost.helpers compact
  have cm := congrArg Cost.clauses compact
  have cl := congrArg Cost.occurrences compact
  have ck := congrArg Cost.width compact
  dsimp only [Cost.add,asserted] at rh rm rl rk ch cm cl ck
  simp only [Nat.add_zero,Nat.zero_add,Nat.zero_max] at rh rm rl rk ch cm cl ck
  refine ⟨?_,?_,?_,?_⟩
  · rw [nt,rh,ch,zero sizes]
    omega
  · rw [mt,rm,cm]
    dsimp only [g]
    omega
  · rw [lt,rl,cl]
    dsimp only [g]
    omega
  · rw [kt,rk,ck,kw]
    exact by omega

end NPFormal.OneHotNarrowComparison
