import NPFormal.HallPrefix

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.BucketElimination

/-- A bucket predicate on a later assignment and one Boolean variable.
Only two failing branches exclude the later assignment. -/
def project {S : Type} (ok : S → Bool → Prop) (s : S) : Prop :=
  ok s false ∨ ok s true

theorem eliminate {S : Type} (rest : S → Prop) (ok : S → Bool → Prop) :
    (∃ s, rest s ∧ project ok s) ↔ ∃ s b, rest s ∧ ok s b := by
  constructor
  · rintro ⟨s,h,hf | ht⟩
    · exact ⟨s,false,h,hf⟩
    · exact ⟨s,true,h,ht⟩
  · rintro ⟨s,b,h,hb⟩
    cases b
    · exact ⟨s,h,Or.inl hb⟩
    · exact ⟨s,h,Or.inr hb⟩

theorem decode {S : Type} (ok : S → Bool → Prop) (s : S)
    (h : project ok s) [Decidable (ok s false)] :
    ok s (if ok s false then false else true) := by
  split
  · assumption
  · exact Or.resolve_left h (by assumption)

/-- Semantic interface of a single table. Assignments retain all their
bits, but the projected predicate ignores the bit just eliminated. -/
structure Stage {A : Type} (before after : A → Prop) where
  write : A → Bool → A
  read : A → Bool
  same : ∀ a, write a (read a) = a
  correct : ∀ a, after a ↔ project (fun s b => before (write s b)) a

inductive Run {A : Type} : (A → Prop) → (A → Prop) → Nat → Type where
  | stop (p) : Run p p 0
  | step {p q r n} (s : Stage p q) (tail : Run q r n) : Run p r (n+1)

variable {A : Type} {p q : A → Prop} {n : Nat}

/-- A model of the original formula satisfies every later projection. -/
theorem forward (run : Run p q n) (a : A) (ha : p a) : q a := by
  induction run with
  | stop => exact ha
  | step s _ ih =>
    apply ih
    apply (s.correct a).mpr
    have h := s.same a
    cases e : s.read a
    · rw [e] at h
      left
      simpa only [h] using ha
    · rw [e] at h
      right
      simpa only [h] using ha

/-- Back substitution in reverse elimination order, choosing zero on ties. -/
noncomputable def restore {p q : A → Prop} {n : Nat} (run : Run p q n) (a : A) : A := by
  classical
  exact match run with
    | .stop _ => a
    | .step (p := f) s tail =>
      let t := restore tail a
      s.write t (if f (s.write t false) then false else true)

theorem backward (run : Run p q n) (a : A) (ha : q a) :
    p (restore run a) := by
  classical
  induction run with
  | stop => exact ha
  | @step f g r m s tail ih =>
    have h := (s.correct _).mp (ih ha)
    exact decode (fun t b => f (s.write t b)) (restore tail a) h

theorem equisat (run : Run p q n) : (∃ a, p a) ↔ ∃ a, q a :=
  ⟨fun ⟨a,h⟩ => ⟨a, forward run a h⟩,
   fun ⟨a,h⟩ => ⟨restore run a, backward run a h⟩⟩

/-- Each premise forbids one extension of the separator valuation.
The premises can have smaller scopes than the separator clause. -/
theorem exclusion {A : Type} (bit : A → Bool) (agree lo hi : A → Prop)
    (left : ∀ a, agree a → lo a → bit a = true)
    (right : ∀ a, agree a → hi a → bit a = false)
    (a : A) (l : lo a) (r : hi a) : ¬agree a := by
  intro h
  have bad := (left a h l).symm.trans (right a h r)
  contradiction

/-- Apply the Hall deficit after hypothetically removing one column.
A complement enumeration is supplied by the recognizer. -/
theorem force {n : Nat} (pick : Fin (n+1) → Fin (n+1) → Prop)
    (enabled : Fin (n+1) → Prop)
    (row : ∀ i, ∃ v, pick i v)
    (distinct : ∀ i j v, pick i v → pick j v → i = j)
    (activate : ∀ i v, pick i v → enabled v)
    (v : Fin (n+1)) (others : Fin n → Fin (n+1))
    (cover : ∀ w, w ≠ v → ∃ j, others j = w) : enabled v := by
  by_cases on : enabled v
  · exact on
  exfalso
  apply HallPrefix.rectangle (fun i j => pick i (others j))
  · intro i
    obtain ⟨w,hw⟩ := row i
    have ne : w ≠ v := by
      intro eq
      exact on (eq ▸ activate i w hw)
    obtain ⟨j,hj⟩ := cover w ne
    exact ⟨j, hj.symm ▸ hw⟩
  · exact fun i j h => distinct i j (others h)

theorem second {n : Nat} (enabled : Fin (n+1) → Prop)
    (pick : Fin (n+1) → Fin n → Prop) (all : ∀ i, enabled i)
    (demand : ∀ i, enabled i → ∃ j, pick i j)
    (mutex : ∀ i r j, enabled i → enabled r → pick i j → pick r j → i = r) :
    False :=
  HallPrefix.rectangle pick (fun i => demand i (all i))
    (fun i r j => mutex i r j (all i) (all r))

def activationSteps (k : Nat) : Nat :=
  (k+1) * HallPrefix.additions (k-1) + k*k + k + (k-1) * (k*(k-1)/2)

example : activationSteps 20 = 516745 := by decide

end NPFormal.BucketElimination
