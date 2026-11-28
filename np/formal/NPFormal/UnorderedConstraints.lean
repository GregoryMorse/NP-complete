import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.UnorderedConstraints

theorem mem_edges {n : Nat} (adjacent : Fin n → Fin n → Bool) (u v : Fin n) :
    (u,v)∈FiniteGraphCounts.edges adjacent ↔ u.val<v.val ∧ adjacent u v=true := by
  simp only [FiniteGraphCounts.edges,List.mem_filter,PermutationMatrix.mem_pairs,Bool.decide_coe]

theorem forall_edges {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (symmetric : ∀ u v, adjacent u v=adjacent v u) (P : Fin n → Fin n → Prop)
    (exchange : ∀ u v, P u v ↔ P v u) :
    (∀ e∈FiniteGraphCounts.edges adjacent, P e.1 e.2) ↔
      ∀ u v, u≠v → adjacent u v=true → P u v := by
  constructor
  · intro all u v different edge
    by_cases less : u.val<v.val
    · exact all (u,v) ((mem_edges adjacent u v).mpr ⟨less,edge⟩)
    · have ne : u.val≠v.val := fun equal => different (Fin.ext equal)
      have reverse : v.val<u.val := by omega
      exact (exchange v u).mp (all (v,u) ((mem_edges adjacent v u).mpr
        ⟨reverse,(symmetric v u).trans edge⟩))
  · intro all e member
    have props := (mem_edges adjacent e.1 e.2).mp member
    have different : e.1≠e.2 := by intro same; have values := congrArg Fin.val same; omega
    exact all e.1 e.2 different props.2

end NPFormal.UnorderedConstraints
