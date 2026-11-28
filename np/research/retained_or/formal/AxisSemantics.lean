import NPFormal.ClauseCosts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.AxisSemantics

def bit (b : Bool) : Nat := if b then 1 else 0

/-- Evaluation of the exact OR prefix rows and the no-second-choice row. -/
def step (seen selected next : Bool) : Bool :=
  (seen || selected || !next) && (!seen || next) && (!selected || next) &&
    (!seen || !selected)

def finish (seen selected : Bool) : Bool :=
  (seen || selected) && (!seen || !selected)

theorem step_iff (seen selected next : Bool) :
    step seen selected next=true ↔ next=(seen || selected) ∧ bit seen+bit selected=bit next := by
  cases seen <;> cases selected <;> cases next <;> decide

theorem finish_iff (seen selected : Bool) :
    finish seen selected=true ↔ bit seen+bit selected=1 := by
  cases seen <;> cases selected <;> decide

def accept (seen : Bool) (last : Bool) : List (Bool × Bool) → Bool
  | [] => finish seen last
  | (selected,next)::rest => step seen selected next && accept next last rest

def prefixes (seen : Bool) : List (Bool × Bool) → Prop
  | [] => True
  | (selected,next)::rest => next=(seen || selected) ∧ prefixes next rest

def choices (inner : List (Bool × Bool)) : Nat :=
  (inner.map (fun entry => bit entry.1)).sum

private theorem bit_or (seen selected : Bool) :
    bit seen+bit selected≤1 → bit seen+bit selected=bit (seen || selected) := by
  cases seen <;> cases selected <;> decide

theorem trace_valid (seen last : Bool) (inner : List (Bool × Bool)) :
    accept seen last inner=true ↔ prefixes seen inner ∧ bit seen+choices inner+bit last=1 := by
  induction inner generalizing seen with
  | nil => simp [accept,prefixes,choices,finish_iff]
  | cons pair rest ih =>
    obtain ⟨selected,next⟩ := pair
    simp only [accept,prefixes,Bool.and_eq_true,step_iff,ih,choices,List.map_cons,List.sum_cons]
    constructor
    · rintro ⟨⟨step,equality⟩,trace,one⟩
      exact ⟨⟨step,trace⟩,by omega⟩
    · rintro ⟨⟨step,trace⟩,one⟩
      have bound : bit seen+bit selected≤1 := by omega
      have equality := (bit_or seen selected bound).trans (congrArg bit step).symm
      exact ⟨⟨step,equality⟩,trace,by omega⟩

def trace (seen : Bool) : List Bool → List (Bool × Bool)
  | [] => []
  | selected::rest =>
    let next := seen || selected
    (selected,next) :: trace next rest

theorem trace_choices (seen : Bool) (selected : List Bool) :
    (trace seen selected).map Prod.fst=selected := by
  induction selected generalizing seen with
  | nil => rfl
  | cons first rest ih => simp [trace,ih]

theorem trace_prefixes (seen : Bool) (selected : List Bool) : prefixes seen (trace seen selected) := by
  induction selected generalizing seen with
  | nil => trivial
  | cons head rest ih => exact ⟨rfl,ih (seen || head)⟩

theorem trace_unique (seen : Bool) (inner : List (Bool × Bool)) (h : prefixes seen inner) :
    inner=trace seen (inner.map Prod.fst) := by
  induction inner generalizing seen with
  | nil => rfl
  | cons first rest ih =>
    obtain ⟨selected,next⟩ := first
    obtain ⟨equal,tail⟩ := h
    subst next
    exact congrArg (fun xs => (selected,seen || selected)::xs) (ih (seen || selected) tail)

theorem choices_trace (seen : Bool) (inner : List Bool) :
    choices (trace seen inner)=(inner.map bit).sum := by
  have same := congrArg (fun xs : List Bool => (xs.map bit).sum) (trace_choices seen inner)
  simpa only [List.map_map,Function.comp_def,choices] using same

/-- The physical prefix rows have one completion for each exactly-one
    axis assignment, while every other choice word has zero. -/
def witnesses (first last : Bool) (middle : List Bool)
    (one : bit first+(middle.map bit).sum+bit last=1) :
    WitnessEquiv Unit {t : List (Bool × Bool) // t.map Prod.fst=middle ∧ accept first last t=true} where
  encode _ := ⟨trace first middle,trace_choices first middle,
    (trace_valid first last _).mpr ⟨trace_prefixes first middle,by rw [choices_trace]; exact one⟩⟩
  decode _ := ()
  decode_encode u := by cases u; rfl
  encode_decode t := by
    apply Subtype.ext
    change trace first middle=t.val
    have law := trace_unique first t.val ((trace_valid first last t.val).mp t.property.2).1
    rw [t.property.1] at law
    exact law.symm

end NPFormal.AxisSemantics
