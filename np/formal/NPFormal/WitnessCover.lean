import NPFormal.RepresentationChecker
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.WitnessCover
open RepresentationChecker

/- A branch function is queried at every computed witness choice. It cannot
   omit a case by supplying an incomplete external branch inventory. -/
inductive Trace where
  | obstruction (world : Nat)
  | cover (certificate : CoverChecker.Trace)
  | branch (children : List Nat → Trace)

def negative (worlds : List Nat) (project : Nat → Nat) (wanted : Nat → Bool) : List Nat :=
  worlds.filter (fun u => !wanted (project u))

def badCheck (holds : Holds) (worlds : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (pool : List Nat) (u : Nat) : Bool :=
  worlds.contains u && (!wanted (project u) && accepts holds pool u)

theorem bad_sound (holds : Holds) (worlds : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (pool clauses : List Nat) (required : Nat) (maximum : Option Nat)
    (u : Nat) (checked : badCheck holds worlds project wanted pool u = true)
    (members : ∀ c ∈ clauses, c ∈ pool)
    (valid : Valid holds worlds project wanted required maximum clauses) : False := by
  have facts : u ∈ worlds ∧ wanted (project u)=false ∧ accepts holds pool u=true := by
    simpa only [badCheck,Bool.and_eq_true,List.contains_iff_mem,Bool.not_eq_true'] using checked
  have accepted := accepts_of_subset holds clauses pool members u facts.2.2
  have wantedTrue := valid.1 u facts.1 accepted
  rw [wantedTrue] at facts
  cases facts.2.1

def check (holds : Holds) (weight : CoverChecker.Weight) (worlds boundaries : List Nat)
    (project : Nat → Nat) (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (slots room : Nat) : List Nat → List Nat → Trace → Bool
  | _,pool,.obstruction u => badCheck holds worlds project wanted pool u
  | _,pool,.cover certificate => CoverChecker.check (fun c u => !holds c u) weight pool
      slots room (negative worlds project wanted) certificate
  | [],_,.branch _ => false
  | x::rest,pool,.branch children => wanted x &&
      (choose required (fiber worlds project x)).all (fun selected =>
        check holds weight worlds boundaries project wanted required maximum slots room
          rest (eligible holds pool selected) (children selected))
termination_by todo => todo.length

theorem check_branch (holds : Holds) (weight : CoverChecker.Weight) (worlds boundaries : List Nat)
    (project : Nat → Nat) (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat)
    (slots room x : Nat) (rest pool : List Nat) (children : List Nat → Trace)
    (positive : wanted x = true)
    (branches : ∀ selected ∈ choose required (fiber worlds project x),
      check holds weight worlds boundaries project wanted required maximum slots room
        rest (eligible holds pool selected) (children selected) = true) :
    check holds weight worlds boundaries project wanted required maximum slots room
      (x::rest) pool (.branch children) = true := by
  simpa only [check,positive,Bool.true_and,List.all_eq_true] using branches

theorem negative_covered (holds : Holds) (worlds : List Nat) (project : Nat → Nat)
    (wanted : Nat → Bool) (required : Nat) (maximum : Option Nat) (clauses : List Nat)
    (valid : Valid holds worlds project wanted required maximum clauses) :
    ∀ u ∈ negative worlds project wanted, ∃ c ∈ clauses, (!holds c u) = true := by
  intro u hu
  obtain ⟨member,bad⟩ := List.mem_filter.mp hu
  have rejected : accepts holds clauses u = false := by
    cases accepted : accepts holds clauses u with
    | false => rfl
    | true =>
      have good := valid.1 u member accepted
      simp only [good,Bool.not_true] at bad
      cases bad
  obtain ⟨c,hc,hfalse⟩ := List.all_eq_false.mp rejected
  exact ⟨c,hc,by simp only [hfalse,Bool.not_false]⟩

/- The cost search is untrusted. Both the witness-choice partition and every
   terminal cover refutation are checked using existing proved interfaces. -/
theorem check_sound (holds : Holds) (weight : CoverChecker.Weight)
    (worlds boundaries : List Nat) (project : Nat → Nat) (wanted : Nat → Bool)
    (required : Nat) (maximum : Option Nat) (slots room : Nat) (todo : List Nat) :
    ∀ pool trace, check holds weight worlds boundaries project wanted required maximum
        slots room todo pool trace = true →
      ∀ clauses, clauses.length ≤ slots → CoverChecker.cost weight clauses ≤ room →
        (∀ c ∈ clauses, c ∈ pool) → ¬ Valid holds worlds project wanted required maximum clauses := by
  induction todo with
  | nil =>
    intro pool trace checked clauses length cost members valid
    cases trace with
    | obstruction u =>
      simp only [check] at checked
      exact bad_sound holds worlds project wanted pool clauses required maximum u checked members valid
    | cover certificate =>
      simp only [check] at checked
      exact CoverChecker.check_sound (fun c u => !holds c u) weight certificate pool slots room
        (negative worlds project wanted) checked clauses
        ⟨length,cost,members,negative_covered holds worlds project wanted required maximum clauses valid⟩
    | branch children => simp only [check,Bool.false_eq_true] at checked
  | cons x rest ih =>
    intro pool trace checked clauses length cost members valid
    cases trace with
    | obstruction u =>
      simp only [check] at checked
      exact bad_sound holds worlds project wanted pool clauses required maximum u checked members valid
    | cover certificate =>
      simp only [check] at checked
      exact CoverChecker.check_sound (fun c u => !holds c u) weight certificate pool slots room
        (negative worlds project wanted) checked clauses
        ⟨length,cost,members,negative_covered holds worlds project wanted required maximum clauses valid⟩
    | branch children =>
      have branches : wanted x = true ∧ ∀ selected ∈ choose required (fiber worlds project x),
          check holds weight worlds boundaries project wanted required maximum slots room
            rest (eligible holds pool selected) (children selected) = true := by
        simpa only [check,Bool.and_eq_true,List.all_eq_true] using checked
      let good := (fiber worlds project x).filter (accepts holds clauses)
      let selected := good.take required
      have enough : required ≤ good.length := (valid.2 x branches.1).1
      have selected_length : selected.length = required := by
        simp only [selected,List.length_take,Nat.min_eq_left enough]
      have sublist : selected.Sublist (fiber worlds project x) :=
        (List.take_sublist required good).trans List.filter_sublist
      have selected_member : selected ∈ choose required (fiber worlds project x) := by
        have member := choose_complete sublist
        rwa [selected_length] at member
      have restricted_members : ∀ c ∈ clauses, c ∈ eligible holds pool selected := by
        intro c hc
        apply List.mem_filter.mpr
        refine ⟨members c hc,List.all_eq_true.mpr ?_⟩
        intro u hu
        have live : u ∈ good := List.mem_of_mem_take hu
        have accepted : accepts holds clauses u = true := (List.mem_filter.mp live).2
        exact List.all_eq_true.mp accepted c hc
      exact ih (eligible holds pool selected) (children selected)
        (branches.2 selected selected_member) clauses length cost restricted_members valid

end NPFormal.WitnessCover
