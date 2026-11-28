import NPFormal.CoverChecker
set_option linter.unusedSimpArgs false

namespace NPFormal.RepresentationChecker

abbrev Holds := Nat → Nat → Bool

def accepts (holds : Holds) (clauses : List Nat) (u : Nat) : Bool :=
  clauses.all (fun c => holds c u)

def fiber (worlds : List Nat) (project : Nat → Nat) (x : Nat) : List Nat :=
  worlds.filter (fun u => project u == x)

def count (holds : Holds) (clauses worlds : List Nat) : Nat :=
  (worlds.filter (accepts holds clauses)).length

/-- Lower and optional upper bounds are per boundary fiber. Negative fibers
must be empty. An upper bound alone is never treated as a count contract. -/
def Valid (holds : Holds) (worlds : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat) (clauses : List Nat) : Prop :=
  (∀ u ∈ worlds, accepts holds clauses u = true → wanted (project u) = true) ∧
  ∀ x, wanted x = true → required ≤ count holds clauses (fiber worlds project x) ∧
    ∀ q, maximum = some q → count holds clauses (fiber worlds project x) ≤ q

def choose {A : Type} : Nat → List A → List (List A)
  | 0,_ => [[]]
  | _+1,[] => []
  | k+1,a::xs => choose (k+1) xs ++ (choose k xs).map (List.cons a)

theorem choose_complete {A : Type} {xs ys : List A} (h : xs.Sublist ys) :
    xs ∈ choose xs.length ys := by
  induction h with
  | slnil => simp [choose]
  | @cons xs ys a h ih =>
    cases xs with
    | nil => simp [choose]
    | cons x xs => simp only [List.length_cons,choose,List.mem_append]; exact Or.inl ih
  | cons_cons a h ih =>
    simp only [List.length_cons,choose,List.mem_append]
    exact Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

theorem filter_length_mono (xs : List Nat) (p q : Nat → Bool)
    (h : ∀ u ∈ xs, p u = true → q u = true) :
    (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have hr := ih (fun u hu => h u (by simp [hu]))
    cases hp : p a with
    | false => cases hq : q a <;> simp [hp,hq] <;> omega
    | true => have hq := h a (by simp) hp; simpa [hp,hq] using hr

theorem accepts_of_subset (holds : Holds) (small large : List Nat)
    (subset : ∀ c ∈ small, c ∈ large) (u : Nat) (h : accepts holds large u = true) :
    accepts holds small u = true :=
  List.all_eq_true.mpr (fun c hc => List.all_eq_true.mp h c (subset c hc))

def eligible (holds : Holds) (pool selected : List Nat) : List Nat :=
  pool.filter (fun c => selected.all (fun u => holds c u))

def obstruct (holds : Holds) (worlds boundaries : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (maximum : Option Nat) (pool : List Nat) : Bool :=
  worlds.any (fun u => accepts holds pool u && !wanted (project u)) ||
    match maximum with
    | none => false
    | some q => boundaries.any (fun x => wanted x && decide (q < count holds pool (fiber worlds project x)))

/-- Saturation over every eligible constraint is a lower bound on the model
set of any candidate accepting the selected witnesses. -/
theorem obstruction_sound (holds : Holds) (worlds boundaries : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat) (pool : List Nat)
    (checked : obstruct holds worlds boundaries project wanted maximum pool = true)
    (clauses : List Nat) (subset : ∀ c ∈ clauses, c ∈ pool)
    (valid : Valid holds worlds project wanted required maximum clauses) : False := by
  have hh := Bool.or_eq_true_iff.mp checked
  cases hh with
  | inl bad =>
    obtain ⟨u,hu,h⟩ := List.any_eq_true.mp bad
    have h1 : accepts holds pool u = true ∧ wanted (project u) = false := by simpa using h
    have good := valid.1 u hu (accepts_of_subset holds clauses pool subset u h1.1)
    rw [good] at h1
    cases h1.2
  | inr over =>
    cases hm : maximum with
    | none => simp [obstruct,hm] at over
    | some q =>
      have ho : boundaries.any (fun x => wanted x && decide (q < count holds pool (fiber worlds project x))) = true := by
        simpa only [hm] using over
      obtain ⟨x,_,hx⟩ := List.any_eq_true.mp ho
      have hx1 : wanted x = true ∧ q < count holds pool (fiber worlds project x) := by simpa using hx
      have le := filter_length_mono (fiber worlds project x) (accepts holds pool) (accepts holds clauses)
        (fun u _ h => accepts_of_subset holds clauses pool subset u h)
      have upper := (valid.2 x hx1.1).2 q hm
      change count holds pool (fiber worlds project x) ≤ count holds clauses (fiber worlds project x) at le
      omega

def check (holds : Holds) (worlds boundaries : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat) : List Nat → List Nat → Bool
  | todo,pool =>
    if obstruct holds worlds boundaries project wanted maximum pool then true else
    match todo with
    | [] => false
    | x::rest => wanted x && (choose required (fiber worlds project x)).all
        (fun selected => check holds worlds boundaries project wanted required maximum rest (eligible holds pool selected))
termination_by todo => todo.length

/-- Splitting a checked proof into independent prefix subproblems leaves the
search semantics unchanged and bounds kernel memory during replay. -/
theorem check_branch (holds : Holds) (worlds boundaries : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (x : Nat) (rest pool : List Nat) (positive : wanted x = true)
    (branches : ∀ selected ∈ choose required (fiber worlds project x),
      check holds worlds boundaries project wanted required maximum rest (eligible holds pool selected) = true) :
    check holds worlds boundaries project wanted required maximum (x::rest) pool = true := by
  rw [check]
  split
  · rfl
  · simpa only [positive,Bool.true_and] using List.all_eq_true.mpr branches

/-- Acceptance excludes every constraint list, with no constraint-count cap.
All witness choices are enumerated; no externally supplied branch list is trusted. -/
theorem check_sound (holds : Holds) (worlds boundaries : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat) (todo : List Nat) :
    ∀ pool, check holds worlds boundaries project wanted required maximum todo pool = true →
      ∀ clauses, (∀ c ∈ clauses, c ∈ pool) →
        ¬ Valid holds worlds project wanted required maximum clauses := by
  induction todo with
  | nil =>
    intro pool checked clauses subset valid
    have bad : obstruct holds worlds boundaries project wanted maximum pool = true := by
      simpa [check] using checked
    exact obstruction_sound holds worlds boundaries project wanted required maximum pool bad clauses subset valid
  | cons x rest ih =>
    intro pool checked clauses subset valid
    cases hb : obstruct holds worlds boundaries project wanted maximum pool with
    | true => exact obstruction_sound holds worlds boundaries project wanted required maximum pool hb clauses subset valid
    | false =>
      have branches : wanted x = true ∧ ∀ selected ∈ choose required (fiber worlds project x),
          check holds worlds boundaries project wanted required maximum rest (eligible holds pool selected) = true := by
        simpa [check,hb,List.all_eq_true] using checked
      let good := (fiber worlds project x).filter (accepts holds clauses)
      let selected := good.take required
      have hlen : required ≤ good.length := (valid.2 x branches.1).1
      have length : selected.length = required := by simp [selected,List.length_take,Nat.min_eq_left hlen]
      have sublist : selected.Sublist (fiber worlds project x) :=
        (List.take_sublist required good).trans List.filter_sublist
      have member : selected ∈ choose required (fiber worlds project x) := by
        have hm := choose_complete sublist
        rwa [length] at hm
      have members : ∀ c ∈ clauses, c ∈ eligible holds pool selected := by
        intro c hc
        apply List.mem_filter.mpr
        refine ⟨subset c hc,List.all_eq_true.mpr ?_⟩
        intro u hu
        have hg : u ∈ good := List.mem_of_mem_take hu
        have hv : accepts holds clauses u = true := (List.mem_filter.mp hg).2
        exact List.all_eq_true.mp hv c hc
      exact ih _ (branches.2 selected member) clauses members valid

end NPFormal.RepresentationChecker
