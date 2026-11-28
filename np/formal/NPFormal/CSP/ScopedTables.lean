import NPFormal.CSP.BooleanTables
import NPFormal.Numeric.NumericRoutes
import NPFormal.FiniteCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ScopedTables
open BooleanTables GadgetSubstitution

/-- Complete a local tuple arbitrarily off scope. Repeated labels read
    their first slot, which keeps the extensional semantics well defined. -/
def extend {V : Type} [BEq V] (scope : List V) (w : Fin scope.length → Bool) (v : V) : Bool :=
  if h : scope.idxOf v<scope.length then w ⟨scope.idxOf v,h⟩ else false

theorem extend_restrict {V : Type} [BEq V] [LawfulBEq V] (scope : List V) (a : V → Bool)
    (v : V) (present : v∈scope) : extend scope (fun i => a (scope.get i)) v=a v := by
  have inBounds := List.idxOf_lt_length_of_mem present
  unfold extend
  rw [dite_eq_left inBounds]
  exact congrArg a (List.getElem_idxOf inBounds)

def Depends {V : Type} (scope : List V) (p : (V → Bool) → Bool) : Prop :=
  ∀ a b, (∀ i∈scope,a i=b i) → p a=p b

def rows {V : Type} [BEq V] (scope : List V) (test : (V → Bool) → Bool) : List (List Bool) :=
  ((CanonicalColumns.columns scope.length).values.filter
    (fun w => test (extend scope w))).map (fun w => scope.map (extend scope w))

/-- Stable row IDs must use the same lexicographic order as the
    normalized Python tables before the hidden-variable adapter. -/
def tabulate {V : Type} [BEq V] (scope : List V) (test : (V → Bool) → Bool) : Table V :=
  ⟨scope,(rows scope test).mergeSort (fun a b => decide (a≤b))⟩

theorem tabulated_rows {V : Type} [BEq V] (scope : List V) (test : (V → Bool) → Bool) :
    (tabulate scope test).rows.Perm (rows scope test) :=
  List.mergeSort_perm _ _

private theorem reads {V : Type} (scope : List V) (a b : V → Bool) (same : scope.map a=scope.map b) :
    ∀ v∈scope,a v=b v := by
  induction scope with
  | nil => simp
  | cons head tail ih =>
    obtain ⟨first,rest⟩ := List.cons.inj same
    intro v present
    rcases List.mem_cons.mp present with rfl|later
    · exact first
    · exact ih rest v later

theorem table_truth {V : Type} [BEq V] [LawfulBEq V] (scope : List V)
    (test : (V → Bool) → Bool) (depends : Depends scope test) (a : V → Bool) :
    scope.map a∈(tabulate scope test).rows ↔ test a=true := by
  rw [(tabulated_rows scope test).mem_iff]
  constructor
  · intro contained
    obtain ⟨w,member,same⟩ := List.mem_map.mp contained
    exact (depends _ _ (reads scope _ _ same)).symm.trans (List.mem_filter.mp member).2
  · intro valid
    let tuple := fun i : Fin scope.length => a (scope.get i)
    have equal := extend_restrict scope a
    apply List.mem_map.mpr
    refine ⟨tuple,List.mem_filter.mpr ⟨(CanonicalColumns.columns scope.length).complete tuple,?_⟩,?_⟩
    · exact (depends _ _ equal).trans valid
    · exact List.map_congr_left equal

def clauseScope {n : Nat} (row : List (Signed (Fin n))) : List (Fin n) :=
  (row.map Signed.var).eraseDups

def clauseTest {n : Nat} (row : List (Signed (Fin n))) (w : Fin n → Bool) : Bool :=
  row.any (fun l => l.eval w)

theorem clause_depends {n : Nat} (row : List (Signed (Fin n))) : Depends (clauseScope row) (clauseTest row) := by
  intro a b agree
  have same : row.map (fun l => l.eval a)=row.map (fun l => l.eval b) := by
    apply List.map_congr_left
    intro l present
    have contained : l.var∈clauseScope row := List.mem_eraseDups.mpr (List.mem_map.mpr ⟨l,present,rfl⟩)
    simp only [Signed.eval,agree l.var contained]
  simpa only [clauseTest,List.any_map,Function.comp_def,id_eq] using congrArg (fun xs => xs.any id) same

def clauseTable {n : Nat} (row : List (Signed (Fin n))) : Table (Fin n) :=
  tabulate (clauseScope row) (clauseTest row)

theorem clause_truth {n : Nat} (row : List (Signed (Fin n))) (a : Fin n → Bool) :
    (clauseTable row).scope.map a∈(clauseTable row).rows ↔ clauseTest row a=true :=
  table_truth _ _ (clause_depends row) a

def signed {n : Nat} (l : Literal n) : Signed (Fin n) := ⟨l.index,l.positive⟩

theorem signed_eval {n : Nat} (l : Literal n) (a : Fin n → Bool) :
    (signed l).eval a=l.eval a := by
  cases l with
  | mk index polarity => cases polarity <;> rfl

def output (p : CNF) : List (Table (Fin p.n)) :=
  p.clauses.map (fun row => clauseTable (row.map signed))

theorem formula_truth (p : CNF) (a : Fin p.n → Bool) :
    accepts (output p) a ↔ p.Satisfied a := by
  rw [PalomarBridge.satisfied_iff_all,List.all_eq_true]
  constructor
  · intro tables row found
    have member : clauseTable (row.map signed) ∈ output p := List.mem_map.mpr ⟨row,found,rfl⟩
    have rule := (clause_truth (row.map signed) a).mp (tables _ member)
    simpa only [clauseTest,List.any_map,Function.comp_def,signed_eval] using rule
  · intro rows table found
    obtain ⟨row,member,rfl⟩ := List.mem_map.mp found
    apply (clause_truth (row.map signed) a).mpr
    simpa only [clauseTest,List.any_map,Function.comp_def,signed_eval] using rows row member

structure Instance where
  n : Nat
  tables : List (Table (Fin n))

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.n → Bool
  valid p w := accepts p.tables w

def reduction : ParsimoniousReduction NumericRoutes.threeSatProblem problem where
  map f := ⟨f.val.n,output f.val⟩
  witnesses f := (WitnessEquiv.refl (Fin f.val.n → Bool)).restrict _ _ (fun a => (formula_truth f.val a).symm)

theorem parameters (f : NumericRoutes.threeSatProblem.Instance) :
    (reduction.map f).n=f.val.n ∧ (reduction.map f).tables.length=f.val.clauses.length := by
  exact ⟨rfl,List.length_map _⟩

end NPFormal.ScopedTables
