import NPFormal.BucketElimination

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PocketProjection

variable {B X I J : Type}

/-- Each exported clause forbids a set of boundary assignments. A cover
is exact if those sets contain all and only nonextendible assignments. -/
def Exact (ok : B → X → Prop) (bad : J → B → Prop) : Prop :=
  ∀ b, (∃ j, bad j b) ↔ ¬ ∃ x, ok b x

theorem boundary {ok : B → X → Prop} {bad : J → B → Prop}
    (h : Exact ok bad) (b : B) : (∀ j, ¬bad j b) ↔ ∃ x, ok b x := by
  classical
  constructor
  · intro all
    apply Classical.byContradiction
    intro no
    obtain ⟨j,hj⟩ := (h b).mpr no
    exact all j hj
  · rintro x j hj
    exact (h b).mp ⟨j,hj⟩ x

/-- Only the interiors have to be disjoint. The same assignment b may be
read by different regions and by the outside formula without restriction. -/
theorem simultaneous {part : I → B → X → Prop} {bad : I → J → B → Prop}
    (h : ∀ i, Exact (part i) (bad i)) (outside : B → Prop) (b : B) :
    (outside b ∧ ∀ i j, ¬bad i j b) ↔
      ∃ models : I → X, outside b ∧ ∀ i, part i b (models i) := by
  classical
  constructor
  · rintro ⟨rest,clauses⟩
    have ex : ∀ i, ∃ x, part i b x := fun i => (boundary (h i) b).mp (clauses i)
    exact ⟨fun i => Classical.choose (ex i), rest, fun i => Classical.choose_spec (ex i)⟩
  · rintro ⟨models,rest,valid⟩
    exact ⟨rest, fun i => (boundary (h i) b).mpr ⟨models i,valid i⟩⟩

/-- Dropping literals from a forbidden point is sound exactly as long as
the enlarged set of assignments remains disjoint from all models. -/
theorem strengthen {ok : B → X → Prop} {bad : J → B → Prop}
    (h : Exact ok bad) (wider : J → B → Prop)
    (contains : ∀ j b, bad j b → wider j b)
    (sound : ∀ j b x, wider j b → ¬ok b x) : Exact ok wider := by
  intro b
  constructor
  · rintro ⟨j,hj⟩ ⟨x,hx⟩
    exact sound j b x hj hx
  · intro no
    obtain ⟨j,hj⟩ := (h b).mpr no
    exact ⟨j,contains j b hj⟩

/-- A proof of a restricted conflict can be discharged into a consequence. -/
theorem discharge {ok : B → X → Prop} (clause : B → Prop)
    (conflict : ∀ b, ¬clause b → ¬ ∃ x, ok b x)
    (b : B) (x : X) (valid : ok b x) : clause b := by
  classical
  apply Classical.byContradiction
  intro h
  exact conflict b h ⟨x,valid⟩

end NPFormal.PocketProjection
