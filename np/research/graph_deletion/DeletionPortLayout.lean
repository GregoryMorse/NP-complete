import DeletionPortProduct
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionPortLayout
open DeletionFan (Fan)
open DeletionPorts (accepts detourSum emittedVertices emittedEdges emitted_sizes)
open DeletionPortSwitches (Islands)
open DeletionPortProduct (Certificate Cover marked_count_lower)

def reference {n : Nat} (g : Fan n) (pairs : Fin g.edges.length → Bool) : Fan n :=
  {g with width := fun i => if pairs i then 2 else 1}

theorem width_lower {n q : Nat} {g : Fan n} {islands : Islands g} (c : Certificate g islands q)
    (pairs : Fin g.edges.length → Bool)
    (marked : ∀ i,pairs i=true → g.width i=1 → islands.marked i=true)
    (source : Enumeration (Cover g q)) (target : Enumeration {w // accepts g (n-q) w})
    (positive : 0<source.values.length) (exactCount : target.values.length=source.values.length)
    (i : Fin g.edges.length) : (reference g pairs).width i≤g.width i := by
  have atLeastOne := c.positive i
  change (if pairs i then 2 else 1)≤g.width i
  cases hp : pairs i
  · exact atLeastOne
  · change 2≤g.width i
    by_cases thin : g.width i=1
    · have many := marked_count_lower c i (marked i hp thin) source target
      omega
    · omega

theorem detours_lower {n : Nat} (g : Fan n) (pairs : Fin g.edges.length → Bool)
    (lower : ∀ i,(reference g pairs).width i≤g.width i) :
    detourSum (reference g pairs)≤detourSum g := by
  unfold detourSum
  change ((List.finRange g.edges.length).map (fun i => (reference g pairs).width i-1)).sum≤_
  have lists (ids : List (Fin g.edges.length)) :
      (ids.map (fun i => (reference g pairs).width i-1)).sum≤(ids.map (fun i => g.width i-1)).sum := by
    induction ids with
    | nil => exact Nat.le_refl 0
    | cons i tail inductionBound =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (Nat.sub_le_sub_right (lower i) 1) inductionBound
  exact lists _

/-- Within this fixed base, exact positive counts require two connectors
    on every pair that is marked when thin. Every other width needs at least
    one. A matching width schedule therefore minimizes both coordinates. -/
theorem size_lower {n q : Nat} {g : Fan n} {islands : Islands g} (c : Certificate g islands q)
    (pairs : Fin g.edges.length → Bool)
    (marked : ∀ i,pairs i=true → g.width i=1 → islands.marked i=true)
    (source : Enumeration (Cover g q)) (target : Enumeration {w // accepts g (n-q) w})
    (positive : 0<source.values.length) (exactCount : target.values.length=source.values.length) :
    (emittedVertices (reference g pairs)).length≤(emittedVertices g).length ∧
    (emittedEdges (reference g pairs)).length≤(emittedEdges g).length := by
  have lower := detours_lower g pairs (width_lower c pairs marked source target positive exactCount)
  obtain ⟨refV,refE⟩ := emitted_sizes (reference g pairs)
  obtain ⟨candV,candE⟩ := emitted_sizes g
  rw [refV,refE,candV,candE]
  change 2*n+2*detourSum (reference g pairs)≤2*n+2*detourSum g ∧
    n+2*g.edges.length+4*detourSum (reference g pairs)≤n+2*g.edges.length+4*detourSum g
  omega

end NPFormal.DeletionPortLayout
