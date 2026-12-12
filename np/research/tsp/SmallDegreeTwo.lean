import DegreeTwoWalk
import BoundedFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SmallDegreeTwo
open DegreeTwoWalk (Graph candidate candidate_ne adjacent_candidate)
open WalkComponents (Connected)
open FiniteRegions (card)

theorem three_at {n : Nat} (g : Graph n) (v : Fin n) (seen : Fin n → Bool)
    (atVertex : seen v=true) (atNeighbors : ∀ u,g.adjacent v u=true → seen u=true) :
    3≤card (List.finRange n) seen := by
  have different (i : Fin 2) : v≠candidate g v i := by
    intro same
    have edge := adjacent_candidate g v i
    rw [← same,g.loopless] at edge
    cases edge
  have unique : [v,candidate g v 0,candidate g v 1].Nodup := by
    simp [different,candidate_ne g v]
  apply unique.length_le_of_subset
  intro u member
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange u,?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with same | same | same
  · simpa only [same] using atVertex
  · rw [same]
    exact atNeighbors _ (adjacent_candidate g v 0)
  · rw [same]
    exact atNeighbors _ (adjacent_candidate g v 1)

/-- Two disjoint components of a simple degree-two graph need six vertices.
    Therefore the production tour circuit can omit reachability below six. -/
theorem connected {n : Nat} (small : n<6) (g : Graph n) (root v : Fin n) :
    Connected g.adjacent root v := by
  let seen := BoundedFrontier.rounds g.adjacent root (n-1)
  have reached (u : Fin n) := BoundedFrontier.exact_at_bound g.adjacent g.symmetric root u
  have left := three_at g root seen (BoundedFrontier.root_reached _ _ _) (fun u edge =>
    (reached u).mpr (.edge edge))
  cases missed : seen v
  · have right := three_at g v (fun u => !(seen u)) (by simp [missed]) (by
      intro u edge
      cases h : seen u
      · rfl
      · have path := (reached u).mp h
        have hit := (reached v).mpr (.join path (.edge ((g.symmetric u v).trans edge)))
        change seen v=true at hit
        rw [missed] at hit
        cases hit)
    have all := FiniteRegions.card_complement (List.finRange n) seen
    rw [List.length_finRange] at all
    omega
  · exact (reached v).mp missed

end NPFormal.SmallDegreeTwo
