import NPFormal.CSP.CSPPrefix
import NPFormal.CSP.FiniteDomainTables
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CSPPrefixTables
open CSPPrefix

private theorem resolved_scope (n : Nat) (ns : List Nat) (bounded : ∀ i∈ns,i<n) :
    (ns.pmap (fun i h => (⟨i,h⟩ : Fin n)) bounded).map Fin.val=ns := by
  induction ns with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.pmap_cons,List.map_cons,ih]

def checkedScope (n : Nat) (entry : Constraint) (bounded : Below n entry) : List (Fin n) :=
  ((scope entry).pmap (fun i h => (⟨i,h⟩ : Fin n)) bounded).eraseDups

theorem retains (n : Nat) (entry : Constraint) (h : Below n entry) (i : Nat)
    (included : i ∈ scope entry) :
    ∃ j∈checkedScope n entry h,j.val=i := by
  rw [← resolved_scope n (scope entry) (fun u seen => h u seen)] at included
  obtain ⟨j,member,equal⟩ := List.mem_map.mp included
  exact ⟨j,List.mem_eraseDups.mpr member,equal⟩

private theorem valid_congr (entry : Constraint) (a b : Complexity.SAT.Assignment)
    (same : ∀ i∈scope entry,a i=b i) : valid a entry=valid b entry := by
  cases entry with
  | gate x y z =>
    simp only [scope] at same
    have hx := same x.var (by simp)
    have hy := same y.var (by simp)
    have hz := same z (by simp)
    simp only [valid,Complexity.SAT.evalLiteral,hx,hy,hz]
  | assertion row =>
    have values : row.map (Complexity.SAT.evalLiteral a)=row.map (Complexity.SAT.evalLiteral b) := by
      apply List.map_congr_left
      intro l member
      have good := same l.var (List.mem_map.mpr ⟨l,member,rfl⟩)
      simp only [Complexity.SAT.evalLiteral,good]
    simpa only [valid,Complexity.SAT.evalClause,List.any_map,Function.comp_def,id_eq] using
      congrArg (fun xs => xs.any id) values

def table (n : Nat) (entry : Constraint) (bounded : Below n entry) :
    BooleanTables.Table (Fin n) :=
  ScopedTables.tabulate (checkedScope n entry bounded) (fun w => valid (PalomarBridge.extend w) entry)

theorem table_truth (n : Nat) (entry : Constraint) (bounded : Below n entry) (w : Fin n → Bool) :
    (table n entry bounded).scope.map w∈(table n entry bounded).rows ↔
      valid (PalomarBridge.extend w) entry=true := by
  apply ScopedTables.table_truth
  intro a b agree
  apply valid_congr
  intro i seen
  obtain ⟨j,selected,position⟩ := retains n entry bounded i seen
  subst i
  have h := agree j selected
  simpa only [PalomarBridge.extend,dite_eq_left j.isLt] using h

def tables (f : NPFormal.CNF) : List (BooleanTables.Table (Fin (output f).1)) :=
  (output f).2.pmap (table (output f).1) (fun entry member => (output_bounds f entry member).1)

theorem tables_truth (f : NPFormal.CNF) (w : Fin (output f).1 → Bool) :
    BooleanTables.accepts (tables f) w ↔ (output f).2.all (valid (PalomarBridge.extend w))=true := by
  rw [List.all_eq_true]
  constructor
  · intro accepted entry member
    apply (table_truth _ entry ((output_bounds f entry member).1) w).mp
    apply accepted
    exact List.mem_pmap.mpr ⟨entry,member,rfl⟩
  · intro entries t included
    obtain ⟨entry,member,rfl⟩ := List.mem_pmap.mp included
    exact (table_truth _ entry _ w).mpr (entries entry member)

def boolean (f : NPFormal.CNF) : ScopedTables.Instance := ⟨(output f).1,tables f⟩

def boolReduction : ParsimoniousReduction satProblem ScopedTables.problem where
  map := boolean
  witnesses f := (CSPPrefix.reduction.witnesses f).trans
    ((WitnessEquiv.refl (Fin (output f).1 → Bool)).restrict _ _ (fun w => (tables_truth f w).symm))

def actual : ParsimoniousReduction satProblem FiniteDomainTables.problem :=
  boolReduction.trans FiniteDomainTables.booleanLift

def threeToCSP : ParsimoniousReduction NumericRoutes.threeSatProblem FiniteDomainTables.problem :=
  TypedCNF.inclusion.trans actual

theorem shape (f : NPFormal.CNF) :
    (actual.map f).n=f.n+helpers (PalomarBridge.formula f) ∧
    (actual.map f).tables.length=f.clauses.length+helpers (PalomarBridge.formula f) ∧
    ∀ i,(actual.map f).domain i=[0,1] := by
  refine ⟨rfl,?_,fun _ => rfl⟩
  change ((tables f).map FiniteDomainTables.boolTable).length=_
  rw [List.length_map]
  unfold tables
  rw [List.length_pmap]
  simpa only [output,PalomarBridge.formula,List.length_map] using
    CSPPrefix.parameters f.n (PalomarBridge.formula f)

end NPFormal.CSPPrefixTables
