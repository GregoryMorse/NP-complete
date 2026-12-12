import NPFormal.Counting

namespace NPFormal.FiniteCardinality

theorem length_le_of_injective {A B : Type} (f : A → B) (inj : ∀ ⦃a b⦄, f a = f b → a = b)
    (source : Enumeration A) (target : Enumeration B) :
    source.values.length ≤ target.values.length := by
  have unique : (source.values.map f).Nodup := source.nodup.map f (fun _ _ ne eq => ne (inj eq))
  have bound := unique.length_le_of_subset (l₂ := target.values) (fun b _ => target.complete b)
  simpa only [List.length_map] using bound

/-- An inclusion of complete finite inventories exhausts the larger inventory
    if the smaller inventory already contains at least as many objects. -/
theorem onto_of_injective_of_count {A B : Type} (f : A → B) (inj : ∀ ⦃a b⦄, f a = f b → a = b)
    (source : Enumeration A) (target : Enumeration B)
    (enough : target.values.length ≤ source.values.length) (b : B) : ∃ a, f a = b := by
  let image := source.values.map f
  apply Classical.byContradiction
  intro absent
  have fresh : b ∉ image := by
    intro member
    obtain ⟨a, _, eq⟩ := List.mem_map.mp member
    exact absent ⟨a, eq⟩
  have unique : image.Nodup := source.nodup.map f (fun _ _ ne eq => ne (inj eq))
  have enlarged : (b :: image).Nodup := List.nodup_cons.mpr ⟨fresh, unique⟩
  have tooMany := enlarged.length_le_of_subset (l₂ := target.values) (fun x _ => target.complete x)
  simp only [image, List.length_cons, List.length_map] at tooMany
  omega

end NPFormal.FiniteCardinality
