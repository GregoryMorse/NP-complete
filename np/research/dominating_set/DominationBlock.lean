import SatDominationSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DominationBlock
open DominatingCover SatDomination

/-- Two designated truth states, at least one private vertex, and the exact
    singleton inventory on a clause-free block. The private vertex supplies
    an obligation that cannot be discharged through a clause wire. -/
structure Template (n : Nat) where
  privateExists : 3 ≤ n
  adjacent : Fin n → Fin n → Bool
  symmetric : ∀ u v, adjacent u v = adjacent v u
  first : ∀ v, closed adjacent v ⟨0,by omega⟩ = true
  second : ∀ v, closed adjacent v ⟨1,by omega⟩ = true
  noPrivateState : ∀ u : Fin n, 2 ≤ u.val → ∃ v, closed adjacent v u = false

theorem closed_sym {n : Nat} (p : Template n) (u v : Fin n) :
    closed p.adjacent u v = closed p.adjacent v u := by
  unfold closed
  rw [beq_swap u v,p.symmetric u v]

theorem order_minimum {n : Nat} (p : Template n) : 4 ≤ n := by
  have enough := p.privateExists
  apply Nat.le_of_not_gt
  intro small
  let a : Fin n := ⟨2,by omega⟩
  obtain ⟨v,miss⟩ := p.noPrivateState a (Nat.le_refl 2)
  have whereV : v.val=0 ∨ v.val=1 ∨ v.val=2 := by omega
  rcases whereV with zero | one | two
  · have same : v=⟨0,by omega⟩ := Fin.ext zero
    rw [same,closed_sym,p.first] at miss
    contradiction
  · have same : v=⟨1,by omega⟩ := Fin.ext one
    rw [same,closed_sym,p.second] at miss
    contradiction
  · have same : v=a := Fin.ext two
    simp [same,closed] at miss

theorem prefix_edges : ∀ u v : Fin 4,
    (u,v) ∈ blockEdges → u.val < v.val ∧ (u.val=0 ∨ u.val=1) := by
  decide

theorem edge_minimum {n : Nat} (p : Template n) :
    5 ≤ (FiniteGraphCounts.edges p.adjacent).length := by
  let label := Fin.castLE (order_minimum p)
  let images := blockEdges.map (fun uv => (label uv.1,label uv.2))
  have nodup : images.Nodup := (by decide : blockEdges.Nodup).map _ (fun ab cd distinct same => by
    apply distinct
    exact Prod.ext (Fin.ext (congrArg (fun q : Fin n × Fin n => q.1.val) same))
      (Fin.ext (congrArg (fun q : Fin n × Fin n => q.2.val) same)))
  have seen : ∀ uv ∈ images, uv ∈ FiniteGraphCounts.edges p.adjacent := by
    intro uv mem
    obtain ⟨⟨u,v⟩,present,rfl⟩ := List.mem_map.mp mem
    obtain ⟨ordered,role⟩ := prefix_edges u v present
    have order : (label u).val < (label v).val := ordered
    have different : label v ≠ label u :=
      fun equal => (Nat.ne_of_lt order) (congrArg Fin.val equal.symm)
    have close : closed p.adjacent (label v) (label u)=true := by
      rcases role with zero | one
      · rw [show label u=⟨0,by have yes := p.privateExists; omega⟩ from Fin.ext zero]
        exact p.first _
      · rw [show label u=⟨1,by have yes := p.privateExists; omega⟩ from Fin.ext one]
        exact p.second _
    have edge : p.adjacent (label v) (label u)=true := by
      simpa [closed,different] using close
    simp only [FiniteGraphCounts.edges,List.mem_filter,PermutationMatrix.mem_pairs]
    exact ⟨order,(p.symmetric _ _).trans edge⟩
  exact nodup.length_le_of_subset seen

def diamond : Template 4 where
  privateExists := by decide
  adjacent := block
  symmetric := by decide
  first := by decide
  second := by decide
  noPrivateState := by decide

theorem diamond_size : (FiniteGraphCounts.edges diamond.adjacent).length=5 := by
  decide

end NPFormal.DominationBlock
