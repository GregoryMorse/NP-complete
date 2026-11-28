import NPFormal.CatalogueBridge
import NPFormal.WitnessCover
import NPFormal.ClauseCosts
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.BoundedCatalogue
open GadgetSubstitution TemplateBridge RepresentationChecker

/- Enumerate raw rows, including order, repetition, tautologies and the empty
   row. A reflected semantic catalogue may compress them without trusting a
   Python normalizer or losing either additive cost coordinate. -/
def rawRows (n : Nat) : Nat → List (List (Signed (Fin n)))
  | 0 => [[]]
  | k+1 => [] :: (literals n).flatMap (fun l => (rawRows n k).map (List.cons l))

theorem rawRows_all_succ {n : Nat} (width : Nat) (predicate : List (Signed (Fin n)) → Bool) :
    (rawRows n (width+1)).all predicate = (predicate [] &&
      (literals n).all (fun l => (rawRows n width).all (fun row => predicate (l::row)))) := by
  rw [rawRows]
  simp only [List.all_cons,List.all_flatMap,List.all_map,Function.comp_def]

/- Explicit list equalities avoid unfolding a concrete semantic predicate
   while assembling independently checked finite slices. -/
theorem all_split {A : Type} (predicate : A → Bool) (xs left right : List A)
    (layout : xs=left++right) (first : left.all predicate=true) (last : right.all predicate=true) :
    xs.all predicate=true := by
  rw [layout,List.all_append,first,last]
  rfl

theorem rawRows_complete {n : Nat} (width : Nat) (row : List (Signed (Fin n)))
    (bound : row.length ≤ width) : row ∈ rawRows n width := by
  induction width generalizing row with
  | zero =>
    have empty : row = [] := List.length_eq_zero_iff.mp (by omega)
    simp only [empty,rawRows,List.mem_cons,List.not_mem_nil,or_false]
  | succ width ih =>
    cases row with
    | nil => simp only [rawRows,List.mem_cons,true_or]
    | cons l rest =>
      apply List.mem_cons.mpr
      apply Or.inr
      apply List.mem_flatMap.mpr
      refine ⟨l,literal_mem l,?_⟩
      exact List.mem_map.mpr ⟨rest,ih rest (by simpa only [List.length_cons] using Nat.le_of_succ_le_succ bound),rfl⟩

def rowCheck {n : Nat} (kind : Kind) (worlds : List Nat) (holds : Holds)
    (weight : CoverChecker.Weight) (poolSize : Nat)
    (represent : List (Signed (Fin n)) → Option Nat) (row : List (Signed (Fin n))) : Bool :=
  match represent row with
  | none => worlds.all (fun u => rowValue kind row u)
  | some c => decide (c < poolSize ∧ weight c ≤ row.length) &&
      worlds.all (fun u => rowValue kind row u == holds c u)

def reflection {n : Nat} (kind : Kind) (worlds : List Nat) (holds : Holds)
    (weight : CoverChecker.Weight) (poolSize width : Nat)
    (represent : List (Signed (Fin n)) → Option Nat) : Bool :=
  (rawRows n width).all (rowCheck kind worlds holds weight poolSize represent)

theorem row_representation {n : Nat} (kind : Kind) (worlds : List Nat) (holds : Holds)
    (weight : CoverChecker.Weight) (poolSize width : Nat)
    (represent : List (Signed (Fin n)) → Option Nat)
    (reflected : reflection kind worlds holds weight poolSize width represent = true)
    (row : List (Signed (Fin n))) (bound : row.length ≤ width) :
    ∃ cs : List Nat, cs.length ≤ 1 ∧ CoverChecker.cost weight cs ≤ row.length ∧
      (∀ c ∈ cs, c ∈ List.range poolSize) ∧
      ∀ u ∈ worlds, accepts holds cs u = rowValue kind row u := by
  have checked := List.all_eq_true.mp reflected row (rawRows_complete width row bound)
  cases hr : represent row with
  | none =>
    have tautology : ∀ u ∈ worlds, rowValue kind row u = true := by
      simpa only [rowCheck,hr,List.all_eq_true] using checked
    exact ⟨[],by simp,by simp [CoverChecker.cost],by simp,fun u hu => (tautology u hu).symm⟩
  | some id =>
    have facts : (id < poolSize ∧ weight id ≤ row.length) ∧
        ∀ u ∈ worlds, rowValue kind row u = holds id u := by
      simpa only [rowCheck,hr,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] using checked
    refine ⟨[id],by simp,by simpa [CoverChecker.cost] using facts.1.2,?_,?_⟩
    · intro c hc
      have same : c = id := by simpa only [List.mem_cons,List.not_mem_nil,or_false] using hc
      subst c
      exact List.mem_range.mpr facts.1.1
    · intro u hu
      simpa only [accepts,List.all_cons,List.all_nil,Bool.and_true] using (facts.2 u hu).symm

theorem formula_representation {n : Nat} (kind : Kind) (worlds : List Nat) (holds : Holds)
    (weight : CoverChecker.Weight) (poolSize width : Nat)
    (represent : List (Signed (Fin n)) → Option Nat)
    (reflected : reflection kind worlds holds weight poolSize width represent = true)
    (rows : Formula (Fin n)) (bounds : ∀ row ∈ rows, row.length ≤ width) :
    ∃ cs : List Nat, cs.length ≤ rows.length ∧
      CoverChecker.cost weight cs ≤ (rows.map List.length).sum ∧
      (∀ c ∈ cs, c ∈ List.range poolSize) ∧
      ∀ u ∈ worlds, accepts holds cs u = evaluate kind rows (world n u) := by
  induction rows with
  | nil => exact ⟨[],by simp,by simp [CoverChecker.cost],by simp,fun _ _ => rfl⟩
  | cons row rows ih =>
    obtain ⟨first,firstM,firstL,firstMembers,firstSem⟩ :=
      row_representation kind worlds holds weight poolSize width represent reflected row (bounds row (by simp))
    obtain ⟨rest,restM,restL,restMembers,restSem⟩ := ih (fun row hr => bounds row (by simp [hr]))
    refine ⟨first++rest,?_,?_,?_,?_⟩
    · simp only [List.length_append,List.length_cons]
      omega
    · have costs := Nat.add_le_add firstL restL
      simpa only [CoverChecker.cost,List.map_append,List.sum_append,List.map_cons,List.sum_cons] using costs
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact firstMembers c hc
      · exact restMembers c hc
    · intro u hu
      change accepts holds (first++rest) u = (rowValue kind row u && evaluate kind rows (world n u))
      simp only [accepts,List.all_append] at *
      rw [firstSem u hu,restSem u hu]

theorem exclusion {n : Nat} (kind : Kind) (worlds boundaries : List Nat) (holds : Holds)
    (weight : CoverChecker.Weight) (poolSize width : Nat)
    (represent : List (Signed (Fin n)) → Option Nat)
    (reflected : reflection kind worlds holds weight poolSize width represent = true)
    (project : Nat → Nat) (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (slots room : Nat) (todo : List Nat) (trace : WitnessCover.Trace)
    (checked : WitnessCover.check holds weight worlds boundaries project wanted required maximum
      slots room todo (List.range poolSize) trace = true)
    (rows : Formula (Fin n)) (bounds : ∀ row ∈ rows, row.length ≤ width)
    (clauseBudget : rows.length ≤ slots) (literalBudget : (rows.map List.length).sum ≤ room) :
    ¬ CatalogueBridge.FormulaValid kind worlds project wanted required maximum rows := by
  intro valid
  obtain ⟨cs,csM,csL,members,semantics⟩ :=
    formula_representation kind worlds holds weight poolSize width represent reflected rows bounds
  have counts (x : Nat) : count holds cs (fiber worlds project x) =
      ((fiber worlds project x).filter (fun u => evaluate kind rows (world n u))).length := by
    apply congrArg List.length
    apply List.filter_congr
    intro u hu
    exact semantics u (List.mem_filter.mp hu).1
  apply WitnessCover.check_sound holds weight worlds boundaries project wanted required maximum
    slots room todo (List.range poolSize) trace checked cs
      (Nat.le_trans csM clauseBudget) (Nat.le_trans csL literalBudget) members
  refine ⟨?_,?_⟩
  · intro u hu accepted
    exact valid.1 u hu ((semantics u hu).symm.trans accepted)
  · intro x hx
    rw [counts]
    exact valid.2 x hx

theorem infeasible {n : Nat} (kind : Kind) (worlds boundaries : List Nat) (holds : Holds)
    (weight : CoverChecker.Weight) (poolSize width : Nat)
    (represent : List (Signed (Fin n)) → Option Nat)
    (reflected : reflection kind worlds holds weight poolSize width represent = true)
    (project : Nat → Nat) (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (todo : List Nat)
    (checked : RepresentationChecker.check holds worlds boundaries project wanted required maximum
      todo (List.range poolSize) = true)
    (rows : Formula (Fin n)) (bounds : ∀ row ∈ rows, row.length ≤ width) :
    ¬ CatalogueBridge.FormulaValid kind worlds project wanted required maximum rows := by
  intro valid
  obtain ⟨cs,_,_,members,semantics⟩ :=
    formula_representation kind worlds holds weight poolSize width represent reflected rows bounds
  have counts (x : Nat) : count holds cs (fiber worlds project x) =
      ((fiber worlds project x).filter (fun u => evaluate kind rows (world n u))).length := by
    apply congrArg List.length
    apply List.filter_congr
    intro u hu
    exact semantics u (List.mem_filter.mp hu).1
  apply RepresentationChecker.check_sound holds worlds boundaries project wanted required maximum
    todo (List.range poolSize) checked cs members
  refine ⟨?_,?_⟩
  · intro u hu accepted
    exact valid.1 u hu ((semantics u hu).symm.trans accepted)
  · intro x hx
    rw [counts]
    exact valid.2 x hx

def countedCheck {n : Nat} (kind : Kind) (worlds boundaries : List Nat)
    (project : Nat → Nat) (wanted : Nat → Bool) (factor : Nat) (rows : Formula (Fin n)) : Bool :=
  worlds.all (fun u => !(evaluate kind rows (world n u)) || wanted (project u)) &&
    boundaries.all (fun x => !wanted x || decide
      (((fiber worlds project x).filter (fun u => evaluate kind rows (world n u))).length = factor))

theorem counted_sound {n : Nat} (kind : Kind) (worlds boundaries : List Nat)
    (project : Nat → Nat) (wanted : Nat → Bool) (factor : Nat) (rows : Formula (Fin n))
    (complete : ∀ x, wanted x=true → x ∈ boundaries)
    (checked : countedCheck kind worlds boundaries project wanted factor rows = true) :
    CatalogueBridge.FormulaValid kind worlds project wanted factor (some factor) rows := by
  have both : worlds.all (fun u => !(evaluate kind rows (world n u)) || wanted (project u)) = true ∧
      boundaries.all (fun x => !wanted x || decide
        (((fiber worlds project x).filter (fun u => evaluate kind rows (world n u))).length = factor)) = true :=
    Eq.mp (Bool.and_eq_true _ _) checked
  refine ⟨?_,?_⟩
  · intro u hu accepted
    have good := List.all_eq_true.mp both.1 u hu
    simpa only [accepted,Bool.not_true,Bool.false_or] using good
  · intro x hx
    have checkedFiber := List.all_eq_true.mp both.2 x (complete x hx)
    have equal : ((fiber worlds project x).filter (fun u => evaluate kind rows (world n u))).length = factor := by
      simpa only [hx,Bool.not_true,Bool.false_or,decide_eq_true_eq] using checkedFiber
    refine ⟨Nat.le_of_eq equal.symm,?_⟩
    intro q same
    cases same
    exact Nat.le_of_eq equal

theorem size_lower {n : Nat} (worlds boundaries : List Nat) (holds : Holds)
    (weight : CoverChecker.Weight) (poolSize width : Nat)
    (represent : List (Signed (Fin n)) → Option Nat)
    (reflected : reflection .cnf worlds holds weight poolSize width represent = true)
    (project : Nat → Nat) (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (positive : 0 < required) (witness : ∃ x, wanted x=true)
    (minClauses minOccurrences : Nat) (todo : List Nat) (mTrace lTrace : WitnessCover.Trace)
    (mChecked : WitnessCover.check holds weight worlds boundaries project wanted required maximum
      (minClauses-1) (width*(minClauses-1)) todo (List.range poolSize) mTrace = true)
    (lChecked : WitnessCover.check holds weight worlds boundaries project wanted required maximum
      (minOccurrences-1) (minOccurrences-1) todo (List.range poolSize) lTrace = true)
    (rows : Formula (Fin n)) (bounds : ∀ row ∈ rows, row.length ≤ width)
    (valid : CatalogueBridge.FormulaValid .cnf worlds project wanted required maximum rows) :
    minClauses ≤ rows.length ∧ minOccurrences ≤ (rows.map List.length).sum := by
  obtain ⟨x,hx⟩ := witness
  have enough := (valid.2 x hx).1
  have nonempty : (fiber worlds project x).filter (fun u => evaluate .cnf rows (world n u)) ≠ [] := by
    intro empty
    rw [empty,List.length_nil] at enough
    omega
  obtain ⟨u,member⟩ := List.exists_mem_of_ne_nil _ nonempty
  have accepted := (List.mem_filter.mp member).2
  have lenLower := ClauseCosts.occurrence_lower_of_satisfied rows (world n u) accepted
  constructor
  · apply Nat.le_of_not_gt
    intro small
    have mBound : rows.length ≤ minClauses-1 := by omega
    have lBound := Nat.le_trans (ClauseCosts.occurrence_upper rows width bounds)
      (Nat.mul_le_mul_left width mBound)
    exact exclusion .cnf worlds boundaries holds weight poolSize width represent reflected project wanted
      required maximum (minClauses-1) (width*(minClauses-1)) todo mTrace mChecked rows bounds mBound lBound valid
  · apply Nat.le_of_not_gt
    intro small
    have lBound : (rows.map List.length).sum ≤ minOccurrences-1 := by omega
    exact exclusion .cnf worlds boundaries holds weight poolSize width represent reflected project wanted
      required maximum (minOccurrences-1) (minOccurrences-1) todo lTrace lChecked rows bounds
        (Nat.le_trans lenLower lBound) lBound valid

end NPFormal.BoundedCatalogue
