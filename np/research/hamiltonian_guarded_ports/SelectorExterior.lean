import SelectorIncidence

namespace NPFormal.SelectorExterior

open SelectorLabels SelectorGraph

theorem exterior_in {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (u : Vertex p k) (v : Fin k) :
    adjacent pairs outside (label u) (label (.exterior v)) = true ↔
      (∃ x, u = .exterior x ∧ (x,v) ∈ outside) ∨ ∃ i, u = .port i false ∧ v = (pairs i).1 := by
  have attachment (i : Fin p) : (u,.exterior v) ∈ pairArcs pairs i ↔
      u = .port i false ∧ v = (pairs i).1 := by simp [pairArcs]
  rw [adjacent_roles]
  constructor
  · intro mem
    rcases List.mem_append.mp mem with internal | external
    · obtain ⟨i, _, inRow⟩ := List.mem_flatMap.mp internal
      exact Or.inr ⟨i,(attachment i).mp inRow⟩
    · obtain ⟨⟨a,b⟩, inOutside, same⟩ := List.mem_map.mp external
      have atV : b = v := Vertex.exterior.inj (congrArg Prod.snd same)
      exact Or.inl ⟨a,(congrArg Prod.fst same).symm,atV ▸ inOutside⟩
  · rintro (⟨x,rfl,active⟩ | ⟨i,atPort,atVertex⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(x,v),active,rfl⟩)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange i,(attachment i).mpr ⟨atPort,atVertex⟩⟩)

theorem exterior_out {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (u : Fin k) (v : Vertex p k) :
    adjacent pairs outside (label (.exterior u)) (label v) = true ↔
      (∃ x, v = .exterior x ∧ (u,x) ∈ outside) ∨ ∃ i, v = .port i true ∧ u = (pairs i).2 := by
  have attachment (i : Fin p) : (.exterior u,v) ∈ pairArcs pairs i ↔
      v = .port i true ∧ u = (pairs i).2 := by simp [pairArcs, and_comm]
  rw [adjacent_roles]
  constructor
  · intro mem
    rcases List.mem_append.mp mem with internal | external
    · obtain ⟨i, _, inRow⟩ := List.mem_flatMap.mp internal
      exact Or.inr ⟨i,(attachment i).mp inRow⟩
    · obtain ⟨⟨a,b⟩, inOutside, same⟩ := List.mem_map.mp external
      have atU : a = u := Vertex.exterior.inj (congrArg Prod.fst same)
      exact Or.inl ⟨b,(congrArg Prod.snd same).symm,atU ▸ inOutside⟩
  · rintro (⟨x,rfl,active⟩ | ⟨i,atPort,atVertex⟩)
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨(u,x),active,rfl⟩)
    · exact List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨i,List.mem_finRange i,(attachment i).mpr ⟨atPort,atVertex⟩⟩)

end NPFormal.SelectorExterior
