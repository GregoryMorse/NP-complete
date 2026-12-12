import Plan
set_option autoImplicit false
set_option warningAsError true

namespace DeletionChoices

/-- Only cycle incidence is needed. A graph may have additional edges,
arbitrary additional obstructions, and unused vertices. -/
structure Ring (g : Family) (v m : Nat) where
  vs : List (Fin v)
  es : List (Fin m)
  simple : vs.Nodup
  unique : es.Nodup
  size : vs.length = es.length
  long : g ≠ .directed → 3 ≤ vs.length
  odd : g = .odd → vs.length % 2 = 1

/-- The nonempty obstruction family has exactly the displayed intersection
of successful singleton cuts. For arc deletion take edge IDs as slots. -/
structure Component (g : Family) where
  v : Nat
  m : Nat
  arcs : Bool
  directed : arcs → g = .directed
  forbidden : Ring g v m → Prop
  obstruction : ∃ c, forbidden c
  incident : Fin v → Fin m → Prop
  degree : ∀ c, forbidden c → ∀ i ∈ c.vs, ∃ j k, j ≠ k ∧ j ∈ c.es ∧ k ∈ c.es ∧
    incident i j ∧ incident i k
  endpoint : ∀ c, forbidden c → ∀ i j, incident i j → j ∈ c.es → i ∈ c.vs
  vertices : List (Fin v)
  edges : List (Fin m)
  distinctV : vertices.Nodup
  distinctE : edges.Nodup
  hitV : ∀ i, i ∈ vertices ↔ ∀ c, forbidden c → i ∈ c.vs
  hitE : ∀ j, j ∈ edges ↔ ∀ c, forbidden c → j ∈ c.es
  useful : 2 ≤ if arcs then edges.length else vertices.length

namespace Component
variable {g : Family}

def radix (p : Component g) := if p.arcs then p.edges.length else p.vertices.length

def cost (e : Bool) (p : Component g) := if e then p.m else p.v

theorem limit {n : Nat} {xs : List (Fin n)} (h : xs.Nodup) : xs.length ≤ n := by
  simpa using h.length_le_of_subset (l₂:=List.finRange n) (fun v _ => List.mem_finRange v)

theorem inside (p : Component g) (c : Ring g p.v p.m) (ok : p.forbidden c) :
    p.radix ≤ c.vs.length := by
  unfold radix
  split
  · rw [c.size]
    exact p.distinctE.length_le_of_subset (fun j hj => (p.hitE j).mp hj c ok)
  · exact p.distinctV.length_le_of_subset (fun i hi => (p.hitV i).mp hi c ok)

theorem excess (p : Component g) (paid : penalty g p.radix = true)
    (c : Ring g p.v p.m) (ok : p.forbidden c) : p.radix < c.vs.length := by
  have := p.inside c ok
  have length := c.long
  have parity := c.odd
  cases g <;> simp [penalty] at paid length parity <;> omega

/-- An unsuccessful vertex of C is absent from some obstruction D. Its
two incident edges in C are also absent from D. This is the extra edge
that a mere lower bound on the number of vertices would miss. -/
theorem second (p : Component g) (paid : penalty g p.radix = true) :
    p.radix+2 ≤ p.v ∧ p.radix+3 ≤ p.m := by
  obtain ⟨c,hc⟩ := p.obstruction
  have tooMany := p.excess paid c hc
  have noArc : p.arcs = false := by
    cases ha : p.arcs
    · rfl
    · have eq := p.directed ha
      cases eq
      simp [penalty] at paid
  have outside : ¬ c.vs ⊆ p.vertices := by
    intro sub
    have := c.simple.length_le_of_subset sub
    simp [radix,noArc] at tooMany
    omega
  unfold List.Subset at outside
  obtain ⟨i,bad⟩ := Classical.not_forall.mp outside
  have hi := Classical.byContradiction (p:=i ∈ c.vs) (fun neg => bad (fun h => False.elim (neg h)))
  have misses := fun h => bad (fun _ => (p.hitV i).mpr h)
  obtain ⟨d,hd⟩ := Classical.not_forall.mp misses
  have ok := Classical.byContradiction (p:=p.forbidden d)
    (fun neg => hd (fun h => False.elim (neg h)))
  have skip : i ∉ d.vs := fun h => hd (fun _ => h)
  have length := p.excess paid d ok
  obtain ⟨j,k,diff,_,_,hj,hk⟩ := p.degree c hc i hi
  have off : ∀ t, p.incident i t → t ∉ d.es :=
    fun t incident mem => skip (p.endpoint d ok i t incident mem)
  have verts := limit (List.nodup_cons.mpr ⟨skip,d.simple⟩)
  have edges := limit (xs:=j::k::d.es) (by simp [diff,off j hj,off k hk,d.unique])
  simp only [List.length_cons] at verts edges
  have := d.size
  omega

theorem charge (e : Bool) (p : Component g) : due g e p.radix ≤ cost e p := by
  obtain ⟨c,hc⟩ := p.obstruction
  have := p.inside c hc
  have hv := limit c.simple
  have he := limit c.unique
  have eq := c.size
  have other := p.second
  unfold due cost
  split
  · rename_i h
    specialize other h
    cases e <;> simp <;> omega
  · cases e <;> simp <;> omega

theorem minimum_cost (e : Bool) (ps : List (Component g)) (a d : Nat) (pos : 0 < d)
    (count : (ps.map radix).prod = 2^a*d) :
    ((plan g a (decide (d>1))).map (due g e)).sum ≤ (ps.map (cost e)).sum := by
  have useful : ∀ r ∈ ps.map radix, 2 ≤ r := by
    intro r hr
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
    exact p.useful
  apply Nat.le_trans (optimal g e _ useful a d pos count)
  clear count useful
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (charge e p) ih

end Component
end DeletionChoices
