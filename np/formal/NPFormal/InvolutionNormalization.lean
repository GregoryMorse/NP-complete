import NPFormal.Composition
set_option linter.unusedSimpArgs false
namespace NPFormal.InvolutionNormalization

/-- A free two-phase symmetry has explicit canonical/tag reconstruction.
    The toggle premise rules out fixed points and ambiguous canonical forms. -/
def witnesses {A : Type} (flip : A → A) (involutive : ∀ a, flip (flip a)=a)
    (canonical : A → Prop) [DecidablePred canonical]
    (toggle : ∀ a, canonical (flip a) ↔ ¬canonical a) :
    WitnessEquiv A ({a // canonical a} × Bool) where
  encode a := if h : canonical a then (⟨a,h⟩,false) else (⟨flip a,(toggle a).mpr h⟩,true)
  decode p := if p.2 then flip p.1.val else p.1.val
  decode_encode a := by
    by_cases h : canonical a
    · simp only [dite_eq_left h,Bool.false_eq_true,ite_false]
    · simp only [dite_eq_right h,ite_true,involutive]
  encode_decode p := by
    rcases p with ⟨a,tag⟩
    cases tag with
    | false => simp only [Bool.false_eq_true,ite_false,dite_eq_left a.property]
    | true =>
      have no : ¬canonical (flip a.val) := by
        intro yes
        exact ((toggle a.val).mp yes) a.property
      simp only [ite_true,dite_eq_right no]
      apply Prod.ext
      · apply Subtype.ext; exact involutive a.val
      · rfl

end NPFormal.InvolutionNormalization
