import NPFormal.FiniteGraphCounts

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasPairs
open FiniteGraphCounts

variable {n : Nat}
abbrev Pair (n : Nat) := Fin n × Fin n

theorem distinct (adj : Fin n → Fin n → Bool) : (edges adj).Nodup := by
  unfold edges
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact ((List.nodup_finRange n).filter _).map _ (fun j k ne eq => ne (Prod.mk.inj eq).2)
  · apply (List.nodup_finRange n).imp
    intro i j ne a ha b hb same
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact ne (Prod.mk.inj same).1

theorem member (adj : Fin n → Fin n → Bool) (i j : Fin n) :
    (i,j) ∈ edges adj ↔ i.val < j.val ∧ adj i j = true := by
  rw [edges,List.mem_filter,PermutationMatrix.mem_pairs]

/-- Every required pair appears, even for comparisons allowing repeated edges. -/
theorem least {α : Type} {xs : List α} (distinct : xs.Nodup) (ys : List α)
    (must : ∀ a ∈ xs, a ∈ ys) : xs ⊆ ys ∧ xs.length ≤ ys.length :=
  ⟨fun a => must a, distinct.length_le_of_subset (fun a => must a)⟩

theorem counts {P Q : Problem} (r : ParsimoniousReduction P Q) (p : P.Instance)
    (a : Enumeration (Solutions P p)) (b : Enumeration (Solutions Q (r.map p))) :
    a.values.length = b.values.length := by
  classical
  exact witness_count_eq (r.witnesses p) a b

end NPFormal.AtlasPairs
