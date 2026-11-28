import NPFormal.FiniteRegions
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.FiniteRegions

theorem any_positive {A : Type} (xs : List A) (p : A → Bool) :
    xs.any p=true ↔ 0<card xs p := by
  constructor
  · intro found
    obtain ⟨a,member,selected⟩ := List.any_eq_true.mp found
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨member,selected⟩)
  · intro positive
    cases table : xs.filter p with
    | nil => simp [card,table] at positive
    | cons a rest =>
      have member : a∈xs.filter p := by simp [table]
      obtain ⟨inList,selected⟩ := List.mem_filter.mp member
      exact List.any_eq_true.mpr ⟨a,inList,selected⟩

theorem any_complement {A : Type} (xs : List A) (p : A → Bool) :
    xs.any (fun a => !(p a))=true ↔ card xs p<xs.length := by
  rw [any_positive]
  have partition := card_complement xs p
  omega

end NPFormal.FiniteRegions
