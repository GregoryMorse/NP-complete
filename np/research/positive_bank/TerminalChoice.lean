import BankPhase

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace PositiveBank.Orientation
open NPFormal NPFormal.TripleBridge
open NPFormal.ExactOnePositiveIndex (negativeLabels)

variable {n : Nat}
abbrev Mask := Bool × Bool × Bool
def allowed (one : Bool) (m : Mask) := truth one m.1 m.2.1 m.2.2
def twist (b : Bool) (l : Literal n) : Literal n := ⟨l.index,changeBit b l.positive⟩
def turn (m : Mask) (t : Triple n) : Triple n :=
  ⟨twist m.1 t.first,twist m.2.1 t.second,twist m.2.2 t.third⟩

/-- The three original-variable ports in each emitted block. -/
inductive Layout (one : Bool) : List (Triple n) → List (Triple n) → Prop where
  | nil : Layout one [] []
  | cons {m : Mask} {t : Triple n} {ts us} :
      allowed one m = true → Layout one ts us → Layout one (t::ts) (turn m t::us)

/-- D labels may use both signs. The remaining labels choose one phase. -/
def clean (D : List (Fin n)) (x : Fin n → Bool) (t : Triple n) : Prop :=
  ∀ l ∈ t.literals, l.index ∉ D → l.eval x = false

theorem conflict (p : Input) (x : Fin p.n → Bool) (D : List (Fin p.n)) :
    negativeLabels (recode p x) ⊆ D ↔ ∀ t ∈ p.tape, clean D x t := by
  rw [labels]
  constructor
  · intro sub t ht l hl free
    have ne : l.positive ≠ x l.index := by
      intro eq
      apply free
      apply sub
      refine List.mem_filter.mpr ⟨List.mem_finRange _,List.any_eq_true.mpr ⟨t,ht,?_⟩⟩
      exact List.any_eq_true.mpr ⟨l,hl,by simp [eq]⟩
    cases a : l.positive <;> cases b : x l.index <;> simp [Literal.eval,a,b] at ne ⊢
  · intro ok i hi
    obtain ⟨_,mem⟩ := List.mem_filter.mp hi
    obtain ⟨t,ht,h⟩ := List.any_eq_true.mp mem
    obtain ⟨l,hl,e⟩ := List.any_eq_true.mp h
    obtain ⟨hu,hv⟩ := Bool.and_eq_true_iff.mp e
    have u := eq_of_beq hu
    have v := eq_of_beq hv
    apply Classical.byContradiction
    intro free
    have impossible := ok t ht l hl (u.symm ▸ free)
    cases b : x i <;> simp [Literal.eval,u,v,b] at impossible

theorem mixed_iff (p : Input) (D : List (Fin p.n)) :
    mixed p ⊆ D ↔ ∃ x, ∀ t ∈ p.tape, clean D x t := by
  constructor
  · intro sub
    exact ⟨flips p,(conflict _ _ _).mp (by rw [mixed_labels]; exact sub)⟩
  · rintro ⟨x,ok⟩ i mem
    have h := (conflict p x D).mpr ok
    rw [labels] at h
    obtain ⟨inside,both⟩ := List.mem_filter.mp mem
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp both
    exact h (List.mem_filter.mpr ⟨inside,by cases x i <;> assumption⟩)

def matchesAt (D : List (Fin n)) (x : Fin n → Bool) (l : Literal n) (b : Bool) :=
  l.index ∉ D → l.eval x = b

theorem twist_eval (x : Fin n → Bool) (l : Literal n) (b : Bool) :
    (twist b l).eval x = false ↔ l.eval x = b := by
  cases b <;> cases a : l.positive <;> cases c : x l.index <;> simp [twist,changeBit,Literal.eval,a,c]

theorem turn_clean (D : List (Fin n)) (x : Fin n → Bool) (t : Triple n) (m : Mask) :
    clean D x (turn m t) ↔ matchesAt D x t.first m.1 ∧ matchesAt D x t.second m.2.1 ∧
      matchesAt D x t.third m.2.2 := by
  simp [clean,turn,Triple.literals,twist_eval,matchesAt]
  <;> first | rfl | simp [twist]

def possible (one : Bool) (D : List (Fin n)) (x : Fin n → Bool) (t : Triple n) :=
  ∃ m, allowed one m = true ∧ matchesAt D x t.first m.1 ∧ matchesAt D x t.second m.2.1 ∧
    matchesAt D x t.third m.2.2

theorem layout_iff (ts : List (Triple n)) (one : Bool) (D : List (Fin n)) (x : Fin n → Bool) :
    (∃ us, Layout one ts us ∧ ∀ u ∈ us, clean D x u) ↔ ∀ t ∈ ts, possible one D x t := by
  induction ts with
  | nil => exact ⟨fun _ _ h => (List.not_mem_nil h).elim,fun _ => ⟨[],.nil,by simp⟩⟩
  | cons t ts ih =>
    rw [List.forall_mem_cons,← ih]
    constructor
    · rintro ⟨us,h,ok⟩
      cases h with
      | @cons m _ _ rest yes layout =>
        exact ⟨⟨m,yes,(turn_clean _ _ _ _).mp (ok _ List.mem_cons_self)⟩,
          rest,layout,fun u hu => ok u (List.mem_cons_of_mem _ hu)⟩
    · rintro ⟨⟨m,yes,ports⟩,rest,layout,ok⟩
      exact ⟨_,.cons yes layout,List.forall_mem_cons.mpr ⟨(turn_clean _ _ _ _).mpr ports,ok⟩⟩

def feasible (p : Input) (one : Bool) (D : List (Fin p.n)) :=
  ∃ us, Layout one p.tape us ∧ mixed ⟨p.n,us⟩ ⊆ D

/-- Exact characterization for any proposed set of split labels. -/
theorem split_iff (p : Input) (one : Bool) (D : List (Fin p.n)) :
    feasible p one D ↔ ∃ x, ∀ t ∈ p.tape, possible one D x t := by
  constructor
  · rintro ⟨us,h,sub⟩
    obtain ⟨x,ok⟩ := (mixed_iff ⟨p.n,us⟩ D).mp sub
    exact ⟨x,(layout_iff _ _ _ _).mp ⟨us,h,ok⟩⟩
  · rintro ⟨x,yes⟩
    obtain ⟨us,h,ok⟩ := (layout_iff _ _ _ _).mpr yes
    exact ⟨us,h,(mixed_iff ⟨p.n,us⟩ D).mpr ⟨x,ok⟩⟩

theorem no_split (one : Bool) (x : Fin n → Bool) (t : Triple n) :
    possible one [] x t ↔ TripleBridge.holds one x t = true := by
  constructor
  · rintro ⟨⟨a,b,c⟩,ok,l,r,s⟩
    unfold TripleBridge.holds
    rw [l (by simp),r (by simp),s (by simp)]
    exact ok
  · exact fun ok => ⟨(t.first.eval x,t.second.eval x,t.third.eval x),ok,
      fun _ => rfl,fun _ => rfl,fun _ => rfl⟩

theorem floor (p : Input) (one : Bool) :
    feasible p one [] ↔ ∃ x, accepts (if one then .exactOne else .nae) p x = true := by
  rw [split_iff]
  cases one <;> simp [no_split,accepts,pin,satisfied,Kind.exact,Kind.normalized,List.all_eq_true]

end PositiveBank.Orientation
