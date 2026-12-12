import CompactAxes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace MatchingChoices
open NPFormal NPFormal.ExactOneMatching
open NPFormal.MatchingPorts (Axis Perfect)
open NPFormal.PermutationMatrix (ExactlyOne)
open NPFormal.MatchingOccurrenceCycle (next previous)

def allowed (s : Bool) (x : Word) : Prop :=
  (0,x.1) ∈ cells s ∧ (1,x.2.1) ∈ cells s ∧ (2,x.2.2) ∈ cells s ∧ perm x

instance (s : Bool) (x : Word) : Decidable (allowed s x) := by
  unfold allowed
  infer_instance

def code (a b c t : Bool) : Word :=
  let lo : Color := if t then 2 else 1
  let hi : Color := if t then 1 else 2
  (if a then 0 else lo, if b then 0 else if a then lo else hi, if c then 0 else hi)

def tag (x : Word) : Bool := (if x.1 == 0 then x.2.1 else x.1) == 2

def project (x : Word) (i : Color) : Color :=
  if i == 0 then x.1 else if i == 1 then x.2.1 else x.2.2

theorem introduce : ∀ s a b c t : Bool, TripleBridge.truth true a b c = true →
    let w := code a b c (s && t)
    allowed s w ∧ (w.1 == 0) = a ∧ (w.2.1 == 0) = b ∧ (w.2.2 == 0) = c ∧
    tag w = (s && t) := by decide +kernel

theorem eliminate : ∀ (s : Bool) (i j k : Color), allowed s (i,j,k) →
    TripleBridge.truth true (i == 0) (j == 0) (k == 0) = true ∧
    code (i == 0) (j == 0) (k == 0) (s && tag (i,j,k)) = (i,j,k) := by decide +kernel

theorem sign_test : ∀ (x y : Bool) (j : Color),
    ((j == 0) == y) = x ↔ (j == 0) = decide (x = y) := by decide

variable (p : Input) (d : Mode)
abbrev Assignment (p : Input) := Fin p.n → Bool

def permitted (f : Palette p) : Prop := ∀ c, allowed (wide d c.val) (localWord p f c)

theorem legal (f : Palette p) (b : Extras p d) :
    Present p d (paint p d f b) ∧ Hits p d (paint p d f b) ↔
      permitted p d f ∧ consistent p f := by
  rw [axes]
  constructor
  · rintro ⟨av,legal,ok⟩
    refine ⟨?_,ok⟩
    intro c
    have mem (j : Color) : (j,f (occurrence c j)) ∈ cells (wide d c.val) := by
      have h := av (.inl (occurrence c j,f (occurrence c j))) (by simp [paint])
      simpa using h
    exact ⟨mem 0,mem 1,mem 2,legal c⟩
  · rintro ⟨valid,consistent⟩
    refine ⟨?_,fun c => (valid c).2.2.2,consistent⟩
    rintro (⟨i,x⟩ | ⟨g,r⟩) hit
    · have eq : f i = x := of_decide_eq_true hit
      subst x
      rw [core_mem]
      have mem (j : Color) : (j,f (occurrence (clauseOf i) j)) ∈ cells (wide d (clauseOf i).val) := by
        have h := valid (clauseOf i)
        rcases (show ∀ x : Color, x=0 ∨ x=1 ∨ x=2 by decide) j with rfl | rfl | rfl
        · exact h.1
        · exact h.2.1
        · exact h.2.2.1
      simpa only [occurrence_split] using mem (positionInClause i)
    · exact free_mem ..

def Agrees (f : Palette p) (w : Assignment p) := ∀ i, value p i (f i) = w (owner p i)

theorem literal_match (f : Palette p) (w : Assignment p) :
    Agrees p f w ↔ ∀ i, (f i == 0) = (literal p i).eval w := by
  simp only [Agrees,value,sign_test,literal_test]

def pattern (w : Assignment p) (t : Bool) (c : Cl p) : Word :=
  let truth := fun j => (literal p (occurrence c j)).eval w
  code (truth 0) (truth 1) (truth 2) (wide d c.val && t)

def color (w : Assignment p) (t : Bool) : Palette p :=
  fun i => project (pattern p d w t (clauseOf i)) (positionInClause i)

@[simp] theorem word_color (w : Assignment p) (t : Bool) (c : Cl p) :
    localWord p (color p d w t) c = pattern p d w t c := by
  simp only [localWord,color,clause_occurrence,position_occurrence]
  rfl

theorem put (w : Assignment p) (t : Bool) (hw : Satisfies p w) :
    permitted p d (color p d w t) ∧ Agrees p (color p d w t) w ∧
      ∀ c, tag (pattern p d w t c) = (wide d c.val && t) := by
  have fact (c : Cl p) := introduce (wide d c.val) _ _ _ t ((triple_exact _).mp (hw c))
  refine ⟨fun c => by rw [word_color]; exact (fact c).1,?_,fun c => (fact c).2.2.2.2⟩
  apply (literal_match p _ _).mpr
  intro i
  have atPos (c : Cl p) (j : Color) :
      (color p d w t (occurrence c j) == 0) = (literal p (occurrence c j)).eval w := by
    simp only [color,clause_occurrence,position_occurrence]
    rcases (show ∀ x : Color, x=0 ∨ x=1 ∨ x=2 by decide) j with rfl | rfl | rfl
    · exact (fact c).2.1
    · exact (fact c).2.2.1
    · exact (fact c).2.2.2.1
  simpa only [occurrence_split] using atPos (clauseOf i) (positionInClause i)

theorem coherent (f : Palette p) (w : Assignment p) (ok : Agrees p f w) :
    consistent p f := by
  intro i
  rw [ok,ok,MatchingOccurrenceCycle.owner_next (owner p) i]

theorem get (f : Palette p) (w : Assignment p) (ok : Agrees p f w)
    (legal : permitted p d f) (t : Bool)
    (read : ∀ c : Cl p, wide d c.val = true → t = tag (localWord p f c)) :
    Satisfies p w ∧ color p d w t = f := by
  have h := (literal_match p f w).mp ok
  have patternEq (c : Cl p) : pattern p d w t c = localWord p f c := by
    have step : (wide d c.val && t) = (wide d c.val && tag (localWord p f c)) := by
      cases eq : wide d c.val
      · rfl
      · rw [read c eq]
    simp only [pattern,← h,step]
    exact (eliminate _ _ _ _ (legal c)).2
  constructor
  · intro c
    rw [triple_exact]
    simp only [← h]
    exact (eliminate _ _ _ _ (legal c)).1
  · funext i
    unfold color
    rw [patternEq]
    have projected (j : Color) : project (localWord p f (clauseOf i)) j = f (occurrence (clauseOf i) j) := by
      rcases (show ∀ x : Color, x=0 ∨ x=1 ∨ x=2 by decide) j with rfl | rfl | rfl <;> rfl
    rw [projected,occurrence_split]

end MatchingChoices
