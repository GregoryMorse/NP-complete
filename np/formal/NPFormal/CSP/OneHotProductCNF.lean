import NPFormal.CSP.OneHotProductRows
import NPFormal.CSP.VariableOneHot
import NPFormal.ExactCover.IndexedExactCover
import NPFormal.MemoizedPrograms
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.OneHotProductCNF
open GadgetSubstitution GuardedPrograms OneHotProductRows PermutationMatrix

def literals {k n : Nat} (id : Fin k → Fin n) : List (Signed (Fin n)) :=
  (List.finRange k).map (fun i => ⟨id i,true⟩)

def axes (n r c : Nat) : List (List (Signed (Fin (n+(r+c))))) :=
  [literals (rowId (r:=r)),literals (colId (c:=c))]

theorem exactly_one_axis {k n : Nat} (id : Fin k → Fin n) (w : Fin n → Bool) :
    OneHotPrograms.good w (literals id)=true ↔ ExactlyOne (w ∘ id) := by
  have values : ((literals id).map (fun l => l.eval w))=(List.finRange k).map (w ∘ id) := by
    simp [literals,List.map_map,Function.comp_def,Signed.eval]
  unfold OneHotPrograms.good
  rw [decide_eq_true_eq,values,List.count_eq_length_filter,List.filter_map,List.length_map]
  have same : (fun i : Fin k => (w (id i))==true)=w ∘ id := by
    funext i
    cases h : w (id i) <;> simp [Function.comp_def,h]
  change ((List.finRange k).filter (fun i => w (id i)==true)).length=1 ↔ _
  rw [same]
  exact IndexedExactCover.exact_column _

def axisPlan (n r c : Nat) : PrefixClauses.Result (n+(r+c)) :=
  VariableOneHot.sequence (fun _ => true) (axes n r c)

def plan {n r c : Nat} (g : Rectangle n r c) : PrefixClauses.Result (n+(r+c)) :=
  let a := axisPlan n r c
  ⟨a.dimension,sourceConstraints a.script (guards g)⟩

def output {n r c : Nat} (g : Rectangle n r c) : CNF := GuardedPrograms.output (plan g).script

theorem valid_iff {n r c : Nat} (g : Rectangle n r c) (w : Word n r c) :
    valid (plan g).script w=true ↔ OneHotProduct.Valid (placement g) (state w) := by
  change valid (sourceConstraints (axisPlan n r c).script (guards g)) w=true ↔ _
  rw [sourceConstraints_valid,Bool.and_eq_true,guards_valid]
  change (valid (VariableOneHot.sequence (fun _ => true) (axes n r c)).script w=true ∧ _) ↔ _
  rw [VariableOneHot.valid_eq]
  simp only [axes,List.all_cons,List.all_nil,Bool.and_true,Bool.and_eq_true,exactly_one_axis,
    OneHotProduct.Valid,state,and_assoc]

def witnesses {n r c : Nat} (g : Rectangle n r c) :
    WitnessEquiv {w : Fin n → Bool // ExactlyOne w} (Solutions satProblem (output g)) :=
  ((OneHotProduct.codec (placement g)).trans ((stateWords n r c).restrict _ _ (fun s => by
    have decoded : state ((stateWords n r c).encode s)=s := (stateWords n r c).decode_encode s
    rw [valid_iff,decoded]))).trans (MemoizedPrograms.cachedWitnesses (plan g).script)

theorem sizes {n r c : Nat} (g : Rectangle n r c) :
    let q := output g
    q.n=n+(r+c)+(r-3+(c-3)) ∧
      q.clauses.length=OneHotPrograms.clauses r+OneHotPrograms.clauses c+3*n+(r*c-n) ∧
      (q.clauses.map List.length).sum=OneHotPrograms.occurrences r+OneHotPrograms.occurrences c+7*n+2*(r*c-n) ∧
      ClauseCosts.width q.clauses=max (max (min 3 r) (min 3 c)) (if n=0 then (if r*c=0 then 0 else 2) else 3) := by
  let a := axisPlan n r c
  have cost := VariableOneHot.sequence_cost (fun _ => true) (axes n r c)
  have lengths : (axes n r c).map List.length=[r,c] := by simp [axes,literals]
  rw [lengths] at cost
  have cost' : VariableOneHot.HasCost a (VariableOneHot.totalCost (fun _ => true) [r,c]) := cost
  rcases cost' with ⟨hs,ms,ls,ws⟩
  simp [VariableOneHot.totalCost,VariableOneHot.blockCost,VariableOneHot.Cost.add] at hs ms ls ws
  let rename := fun i => FunctionalBlocks.Program.liftLiteral (program a.script) ⟨i,true⟩
  have renameSizes := substitution_sizes rename (guards g)
  have outDims : (output g).n=a.dimension := rfl
  have lengthsPreserved : (output g).clauses.map List.length=(rows (plan g).script).map List.length := by
    simp [output,GuardedPrograms.output,FiniteCNF.formula,List.map_map,Function.comp_def]
  have rowsPreserved := congrArg List.length lengthsPreserved
  simp only [List.length_map] at rowsPreserved
  refine ⟨outDims.trans hs,?_,?_,?_⟩
  · rw [rowsPreserved]
    change (rows a.script ++ substitute rename (guards g)).length=_
    rw [List.length_append,ms,renameSizes.1,guard_clauses]
    omega
  · rw [lengthsPreserved]
    change ((rows a.script ++ substitute rename (guards g)).map List.length).sum=_
    rw [List.map_append,List.sum_append,ls,renameSizes.2,guard_occurrences]
    omega
  · rw [ClauseCosts.width,lengthsPreserved]
    change ClauseCosts.width (rows a.script ++ substitute rename (guards g))=_
    rw [ClauseCosts.width_append,ws,ClauseCosts.width_substitute,guard_width]

end NPFormal.OneHotProductCNF
