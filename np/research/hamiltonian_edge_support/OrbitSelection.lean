import NPFormal.Witness

/- Two predicates that each select one point per free involution have equivalent subtypes. -/
namespace NPFormal.OrbitSelection

def choose {A : Type} (flip : A → A) (P : A → Prop) [DecidablePred P]
    (toggle : ∀ a, P (flip a) ↔ ¬ P a) (a : A) : Subtype P :=
  if h : P a then ⟨a, h⟩ else ⟨flip a, (toggle a).mpr h⟩

theorem choose_here {A : Type} (flip : A → A) (P : A → Prop) [DecidablePred P]
    (toggle : ∀ a, P (flip a) ↔ ¬ P a) (a : A) (yes : P a) :
    (choose flip P toggle a).val = a := by
  simp [choose, yes]

theorem choose_there {A : Type} (flip : A → A) (P : A → Prop) [DecidablePred P]
    (toggle : ∀ a, P (flip a) ↔ ¬ P a) (a : A) (no : ¬ P a) :
    (choose flip P toggle a).val = flip a := by
  simp [choose, no]

theorem choose_flip {A : Type} (flip : A → A) (twice : ∀ a, flip (flip a) = a)
    (P : A → Prop) [DecidablePred P] (toggle : ∀ a, P (flip a) ↔ ¬ P a) (a : A) :
    choose flip P toggle (flip a) = choose flip P toggle a := by
  apply Subtype.ext
  by_cases yes : P a
  · have no : ¬ P (flip a) := fun accepted => (toggle a).mp accepted yes
    rw [choose_there flip P toggle _ no, choose_here flip P toggle _ yes, twice]
  · have atOther : P (flip a) := (toggle a).mpr yes
    rw [choose_here flip P toggle _ atOther, choose_there flip P toggle _ yes]

theorem choose_marked {A : Type} (flip : A → A) (P : A → Prop) [DecidablePred P]
    (toggle : ∀ a, P (flip a) ↔ ¬ P a) (a : Subtype P) :
    choose flip P toggle a.val = a :=
  Subtype.ext (choose_here flip P toggle a.val a.property)

def between {A : Type} (flip : A → A) (twice : ∀ a, flip (flip a) = a)
    (P Q : A → Prop) [DecidablePred P] [DecidablePred Q]
    (left : ∀ a, P (flip a) ↔ ¬ P a) (right : ∀ a, Q (flip a) ↔ ¬ Q a) :
    WitnessEquiv (Subtype P) (Subtype Q) where
  encode a := choose flip Q right a.val
  decode b := choose flip P left b.val
  decode_encode a := by
    change choose flip P left (choose flip Q right a.val).val = a
    by_cases stays : Q a.val
    · rw [choose_here flip Q right _ stays, choose_marked flip P left a]
    · rw [choose_there flip Q right _ stays, choose_flip flip twice P left, choose_marked flip P left a]
  encode_decode b := by
    change choose flip Q right (choose flip P left b.val).val = b
    by_cases stays : P b.val
    · rw [choose_here flip P left _ stays, choose_marked flip Q right b]
    · rw [choose_there flip P left _ stays, choose_flip flip twice Q right, choose_marked flip Q right b]

end NPFormal.OrbitSelection
