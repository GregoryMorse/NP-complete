import OptionalTape
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OptionalCount
open PortGraphs OptionalTape TypedGraphRoutes SatPorts

/-- Assemble the separate fibers without assuming a common divisor. -/
def split {A B : Type} (p : B → A) :
    WitnessEquiv B (Σ a, {b // p b=a}) where
  encode b := ⟨p b,b,rfl⟩
  decode w := w.2.val
  decode_encode _ := rfl
  encode_decode w := by rcases w with ⟨a,b,rfl⟩; rfl

def recode {A : Type} {B C : A → Type} (e : ∀ a,WitnessEquiv (B a) (C a)) :
    WitnessEquiv (Sigma B) (Sigma C) where
  encode w := ⟨w.1,(e w.1).encode w.2⟩
  decode w := ⟨w.1,(e w.1).decode w.2⟩
  decode_encode w := by rcases w with ⟨a,b⟩; exact congrArg (Sigma.mk a) ((e a).decode_encode b)
  encode_decode w := by rcases w with ⟨a,c⟩; exact congrArg (Sigma.mk a) ((e a).encode_decode c)

variable (d : Bool) (f : CNF)

abbrev Tags (f : CNF) := Σ w : Model f, Fin (weight f w.val)
abbrev Target := Solutions (cycleProblem d) ((SatPorts.decision d).map f)

def liveTags (order : PortTape.RowOrder f) (live : 0<f.n) :
    WitnessEquiv (Solutions (cycleProblem d) (graph d f order false live)) (Tags f) :=
  (graphWitnesses d f order false live).symm.trans
    ((split (project f order live)).trans (recode (fiber f order live)))

def singleton (one : ∀ w : Model f, weight f w.val=1) : WitnessEquiv (Model f) (Tags f) :=
  ((CountedProjection.constantTags (fun w : Model f => weight f w.val) 1 one).trans
    (unitProduct _)).symm

/-- Every cycle of the actual decision output has one source word and a tag
whose range is the product of true occurrence counts for that word. -/
def tags : WitnessEquiv (Target d f) (Tags f) := by
  change WitnessEquiv (Solutions (cycleProblem d) (output d false f)) _
  by_cases ok : ExactOneEmission.bad f=false
  · by_cases live : 0<f.n
    · simp only [output,dite_eq_left ok,dite_eq_left live,Bool.false_eq_true,ite_false]
      exact liveTags d f (WitnessEquiv.refl _) live
    · simp only [output,dite_eq_left ok,dite_eq_right live]
      have size : f.n=0 := by omega
      apply (emptyWitnesses d f ok size).symm.trans
      apply singleton
      intro w
      have empty : f.clauses.length=0 := by rw [good_zero_clauses f ok size]; rfl
      have first (n : Nat) (zero : n=0) (q : Fin n → Nat) :
          PrivateBlocks.product n q=1 := by subst n; rfl
      exact first _ empty _
  · simp only [output,dite_eq_right ok]
    exact (impossibleWitnesses d f (Bool.eq_true_of_ne_false ok)).symm.trans
      (singleton f (fun w => (empty_clause_false f (Bool.eq_true_of_ne_false ok) w).elim))

theorem total (src : Enumeration (Model f)) (dst : Enumeration (Target d f)) :
    dst.values.length=(src.values.map (fun w => weight f w.val)).sum := by
  classical
  exact CountedProjection.weighted_count (fun w : Model f => weight f w.val) (tags d f) src dst

def uniform (q : Nat) (same : ∀ w : Model f, weight f w.val=q) :
    WitnessEquiv (Target d f) (Model f × Fin q) :=
  (tags d f).trans (CountedProjection.constantTags _ _ same)

theorem count (q : Nat) (same : ∀ w : Model f, weight f w.val=q)
    (src : Enumeration (Model f)) (dst : Enumeration (Target d f)) :
    dst.values.length=src.values.length*q := by
  classical
  exact uniform_count_eq (uniform d f q same) src dst

def exact (same : ∀ w : Model f, weight f w.val=1) :
    WitnessEquiv (Model f) (Target d f) :=
  (singleton f same).trans (tags d f).symm

end NPFormal.OptionalCount
