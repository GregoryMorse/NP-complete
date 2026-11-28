import NPFormal.Counting
set_option linter.unusedSimpArgs false
namespace NPFormal.MonotoneFibers

/-- Inclusion and equal finite cardinality reflect membership, even if the
    inventory repeats worlds. Completeness is a separate caller premise. -/
theorem filter_reflect {W : Type} (worlds : List W) (small large : W → Bool)
    (contained : ∀ w ∈ worlds, small w=true → large w=true)
    (same : (worlds.filter small).length=(worlds.filter large).length)
    (w : W) (member : w ∈ worlds) (accepted : large w=true) : small w=true := by
  have restrict : (worlds.filter large).filter small=worlds.filter small := by
    rw [List.filter_filter]
    apply List.filter_congr
    intro w hw
    cases hs : small w with
    | false => simp [hs]
    | true => simp [hs,contained w hw hs]
  have full : ((worlds.filter large).filter small).length=(worlds.filter large).length := by
    rw [restrict,same]
  exact List.length_filter_eq_length_iff.mp full w (List.mem_filter.mpr ⟨member,accepted⟩)

/-- Positive equal-size fibers nested in a common top fiber share every top
    witness. No enumeration of all possible selections is necessary. -/
theorem shared_world {X W I : Type} (worlds : List W) (relation : X → W → Bool)
    (top : X) (point : I → X)
    (positive : 0<(worlds.filter (relation top)).length)
    (contained : ∀ i w, w ∈ worlds → relation (point i) w=true → relation top w=true)
    (same : ∀ i, (worlds.filter (relation (point i))).length=(worlds.filter (relation top)).length) :
    ∃ w ∈ worlds, relation top w=true ∧ ∀ i, relation (point i) w=true := by
  obtain ⟨w,hw⟩ := List.exists_mem_of_length_pos positive
  obtain ⟨member,accepted⟩ := List.mem_filter.mp hw
  exact ⟨w,member,accepted,fun i => filter_reflect worlds _ _ (contained i) (same i) w member accepted⟩

end NPFormal.MonotoneFibers
