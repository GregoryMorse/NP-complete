import Std

set_option autoImplicit false
set_option warningAsError true

/-! Semantics of one symmetry comparison and one BVA rectangle.
These theorems do not verify parsing, discovery or the emitted LRAT stream. -/

namespace NPFormal.CertifiedRewrite

def selector (a b q : Bool) : Prop :=
  (q = false ∨ a = true) ∧ (q = false ∨ b = false) ∧
  (q = true ∨ a = false ∨ b = true)

theorem selector_iff (a b q : Bool) : selector a b q ↔ q = (a && !b) := by
  unfold selector
  cases a <;> cases b <;> cases q <;> decide

def gate (x sx q y : Bool) : Prop :=
  (y = false ∨ q = true ∨ x = true) ∧
  (y = false ∨ q = false ∨ sx = true) ∧
  (y = true ∨ q = true ∨ x = false) ∧
  (y = true ∨ q = false ∨ sx = false)

theorem gate_iff (x sx q y : Bool) :
    gate x sx q y ↔ y = (if q then sx else x) := by
  unfold gate
  cases x <;> cases sx <;> cases q <;> cases y <;> decide

variable {V : Type} (σ : V → V) (a : V) (F : (V → Bool) → Prop)

def ordered (v : V → Bool) : Prop := v a = false ∨ v (σ a) = true

def image (v : V → Bool) (x : V) : Bool :=
  if v a && !v (σ a) then v (σ x) else v x

theorem image_fixed (v : V → Bool) (x : V) (fixed : σ x = x) :
    image σ a v x = v x := by simp [image, fixed]

/-- On a signed literal domain the selected image is still a valuation. -/
theorem image_signed (neg : V → V) (commute : ∀ x, σ (neg x) = neg (σ x))
    (v : V → Bool) (valid : ∀ x, v (neg x) = !(v x)) (x : V) :
    image σ a v (neg x) = !(image σ a v x) := by
  unfold image
  rw [commute, valid, valid]
  split <;> rfl

theorem ordered_fixed (v : V → Bool) (ok : ordered σ a v) :
    image σ a v = v := by
  funext x
  rcases ok with ha | hb
  · simp [image, ha]
  · simp [image, hb]

theorem image_iff (v w : V → Bool) (q : Bool) (sel : selector (v a) (v (σ a)) q) :
    (∀ x, gate (v x) (v (σ x)) q (w x)) ↔ w = image σ a v := by
  rw [selector_iff] at sel
  subst q
  simp only [gate_iff, image, funext_iff]

theorem image_ok (inv : σ (σ a) = a)
    (symm : ∀ v, F v → F (v ∘ σ)) (v : V → Bool) (sat : F v) :
    F (image σ a v) ∧ ordered σ a (image σ a v) := by
  by_cases flip : (v a && !v (σ a)) = true
  · have eq : image σ a v = v ∘ σ := by funext x; simp [image, flip]
    rw [eq]
    exact ⟨symm v sat, Or.inr (by simpa [inv] using (Bool.and_eq_true_iff.mp flip).1)⟩
  · have eq : image σ a v = v := by funext x; simp [image, flip]
    rw [eq]
    refine ⟨sat, ?_⟩
    unfold ordered
    cases ha : v a <;> cases hb : v (σ a) <;> simp_all

theorem satisfiable_iff (inv : σ (σ a) = a) (symm : ∀ v, F v → F (v ∘ σ)) :
    (∃ v, F v) ↔ ∃ w, F w ∧ ordered σ a w := by
  constructor
  · rintro ⟨v, h⟩
    exact ⟨_, image_ok σ a F inv symm v h⟩
  · rintro ⟨w, h, _⟩
    exact ⟨w, h⟩

variable {I J : Type} (L : I → Prop) (R : J → Prop)

/-- Each R j is the value of an arbitrary residual disjunction. -/
def factor (z : Bool) : Prop :=
  (∀ j, z = true ∨ R j) ∧ (∀ i, z = false ∨ L i)

theorem rectangle : (∀ i j, L i ∨ R j) ↔ ∃ z, factor L R z := by
  constructor
  · intro h
    by_cases all : ∀ i, L i
    · exact ⟨true, fun _ => Or.inl rfl, fun i => Or.inr (all i)⟩
    · obtain ⟨i, hi⟩ := Classical.not_forall.mp all
      exact ⟨false, fun j => Or.inr ((h i j).resolve_left hi), fun _ => Or.inl rfl⟩
  · rintro ⟨z, left, right⟩ i j
    cases z
    · exact Or.inr ((left j).resolve_left (by decide))
    · exact Or.inl ((right i).resolve_left (by decide))

theorem double_extension :
    (factor L R false ∧ factor L R true) ↔ (∀ i, L i) ∧ (∀ j, R j) := by
  simp [factor, and_comm]

end NPFormal.CertifiedRewrite
