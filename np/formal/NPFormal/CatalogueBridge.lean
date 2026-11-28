import NPFormal.TemplateBridge
import NPFormal.RepresentationChecker
set_option linter.unusedSimpArgs false

namespace NPFormal.CatalogueBridge
open GadgetSubstitution TemplateBridge RepresentationChecker

/-- None represents a tautology; every other representative must be in range
and agree on every counted world. This is stronger than cover domination. -/
def semanticSlice {n : Nat} (kind : Kind) (worlds : List Nat) (holds : Holds)
    (poolSize : Nat) (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Option Nat) (a : Signed (Fin n)) : Bool :=
  (literals n).all (fun b => (literals n).all (fun c =>
    match represent a b c with
    | none => worlds.all (fun u => rowValue kind [a,b,c] u)
    | some id => decide (id < poolSize) && worlds.all (fun u => rowValue kind [a,b,c] u == holds id u)))

def semanticReflection {n : Nat} (kind : Kind) (worlds : List Nat) (holds : Holds)
    (poolSize : Nat) (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Option Nat) : Bool :=
  (literals n).all (semanticSlice kind worlds holds poolSize represent)

theorem row_representation {n : Nat} (kind : Kind) (worlds : List Nat) (holds : Holds)
    (poolSize : Nat) (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Option Nat)
    (checked : semanticReflection kind worlds holds poolSize represent = true)
    (row : List (Signed (Fin n))) (arity : row.length = 3) :
    ∃ cs : List Nat, (∀ c ∈ cs, c ∈ List.range poolSize) ∧
      ∀ u ∈ worlds, accepts holds cs u = rowValue kind row u := by
  obtain ⟨a,b,c,rfl⟩ := triple_of_length row arity
  have ha := List.all_eq_true.mp checked a (literal_mem a)
  have hb := List.all_eq_true.mp ha b (literal_mem b)
  have hc := List.all_eq_true.mp hb c (literal_mem c)
  cases hr : represent a b c with
  | none =>
    have hv : ∀ u ∈ worlds, rowValue kind [a,b,c] u = true := by
      simpa [hr,List.all_eq_true] using hc
    exact ⟨[],by simp,fun u hu => (hv u hu).symm⟩
  | some id =>
    have hv : id < poolSize ∧ ∀ u ∈ worlds, rowValue kind [a,b,c] u = holds id u := by
      simpa [hr,List.all_eq_true] using hc
    refine ⟨[id],?_,?_⟩
    · intro c hc; have he : c = id := by simpa using hc
      rw [he]; exact List.mem_range.mpr hv.1
    · intro u hu; simpa [accepts] using (hv.2 u hu).symm

theorem formula_representation {n : Nat} (kind : Kind) (worlds : List Nat) (holds : Holds)
    (poolSize : Nat) (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Option Nat)
    (checked : semanticReflection kind worlds holds poolSize represent = true)
    (rows : Formula (Fin n)) (arity : ∀ row ∈ rows, row.length = 3) :
    ∃ cs : List Nat, (∀ c ∈ cs, c ∈ List.range poolSize) ∧
      ∀ u ∈ worlds, accepts holds cs u = evaluate kind rows (world n u) := by
  induction rows with
  | nil => exact ⟨[],by simp,fun _ _ => rfl⟩
  | cons row rows ih =>
    obtain ⟨cs,hm,he⟩ := row_representation kind worlds holds poolSize represent checked row (arity row (by simp))
    obtain ⟨tail,ht,het⟩ := ih (fun row hr => arity row (by simp [hr]))
    refine ⟨cs++tail,?_,?_⟩
    · intro c hc; rcases List.mem_append.mp hc with hc | hc
      · exact hm c hc
      · exact ht c hc
    · intro u hu
      change accepts holds (cs++tail) u = (rowValue kind row u && evaluate kind rows (world n u))
      have append : accepts holds (cs++tail) u = (accepts holds cs u && accepts holds tail u) := by
        simp [accepts,List.all_append]
      rw [append,he u hu,het u hu]

def FormulaValid {n : Nat} (kind : Kind) (worlds : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat) (rows : Formula (Fin n)) : Prop :=
  (∀ u ∈ worlds, evaluate kind rows (world n u) = true → wanted (project u) = true) ∧
  ∀ x, wanted x = true →
    required ≤ ((fiber worlds project x).filter (fun u => evaluate kind rows (world n u))).length ∧
    ∀ q, maximum = some q → ((fiber worlds project x).filter (fun u => evaluate kind rows (world n u))).length ≤ q

theorem lower_requirement {n : Nat} (kind : Kind) (worlds : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required lower : Nat) (maximum : Option Nat)
    (weaker : lower ≤ required) (rows : Formula (Fin n))
    (valid : FormulaValid kind worlds project wanted required maximum rows) :
    FormulaValid kind worlds project wanted lower none rows := by
  refine ⟨valid.1,?_⟩
  intro x hx
  refine ⟨Nat.le_trans weaker (valid.2 x hx).1,?_⟩
  intro q impossible
  cases impossible

/-- Positive exact or uniform counts imply the weaker decision contract.
This direction is valid for every helper count; no fixed-capacity shortcut is used. -/
theorem to_decision {n : Nat} (kind : Kind) (worlds : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (positive : 0 < required) (rows : Formula (Fin n))
    (valid : FormulaValid kind worlds project wanted required maximum rows) :
    FormulaValid kind worlds project wanted 1 none rows := by
  refine ⟨valid.1,?_⟩
  intro x hx
  refine ⟨Nat.le_trans positive (valid.2 x hx).1,?_⟩
  intro q impossible
  cases impossible

/-- Completeness of the signed catalogue plus sound witness-choice refutation
excludes actual formulas of every constraint count at the stated slots. -/
theorem infeasible {n : Nat} (kind : Kind) (worlds boundaries : List Nat)
    (project : Nat → Nat) (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (poolSize : Nat) (represent : Signed (Fin n) → Signed (Fin n) → Signed (Fin n) → Option Nat)
    (holds : Holds)
    (reflected : semanticReflection kind worlds holds poolSize represent = true)
    (todo : List Nat)
    (checked : check holds worlds boundaries project wanted required maximum todo (List.range poolSize) = true) :
    ∀ rows : Formula (Fin n), (∀ row ∈ rows, row.length = 3) →
      ¬ FormulaValid kind worlds project wanted required maximum rows := by
  intro rows arity valid
  obtain ⟨cs,hm,he⟩ := formula_representation kind worlds holds poolSize represent reflected rows arity
  have counts (x : Nat) : count holds cs (fiber worlds project x) =
      ((fiber worlds project x).filter (fun u => evaluate kind rows (world n u))).length := by
    apply congrArg List.length
    apply List.filter_congr
    intro u hu
    exact he u (List.mem_filter.mp hu).1
  apply check_sound holds worlds boundaries project wanted required maximum todo (List.range poolSize) checked cs hm
  refine ⟨?_,?_⟩
  · intro u hu hv; exact valid.1 u hu ((he u hu).symm.trans hv)
  · intro x hx
    rw [counts]
    exact valid.2 x hx

end NPFormal.CatalogueBridge
