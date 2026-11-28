import NPFormal.GraphSubset.SetPackingSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SetPackingBridge
open FiniteRegions FiniteGraphCounts

def Conflicts {u : Nat} (g : SymmetricGraphs.Instance) (has : Fin g.n → Fin u → Bool) : Prop :=
  ∀ a b,a≠b → ((∃ e,has a e=true ∧ has b e=true) ↔ g.adjacent a b=true)

def TwoUsers {n u : Nat} (has : Fin n → Fin u → Bool) : Prop :=
  ∀ e a b c,has a e=true → has b e=true → has c e=true → a=b ∨ a=c ∨ b=c

def TriangleFree (g : SymmetricGraphs.Instance) : Prop :=
  ∀ a b c,a≠b → a≠c → b≠c → g.adjacent a b=true → g.adjacent a c=true → g.adjacent b c=true → False

theorem triangle_forces_two {u : Nat} (g : SymmetricGraphs.Instance) (has : Fin g.n → Fin u → Bool)
    (same : Conflicts g has) (noTriangle : TriangleFree g) : TwoUsers has := by
  intro e a b c first second third
  by_cases ab : a=b
  · exact Or.inl ab
  · by_cases ac : a=c
    · exact Or.inr (Or.inl ac)
    · by_cases bc : b=c
      · exact Or.inr (Or.inr bc)
      · exact (noTriangle a b c ab ac bc ((same a b ab).mp ⟨e,first,second⟩)
          ((same a c ac).mp ⟨e,first,third⟩) ((same b c bc).mp ⟨e,second,third⟩)).elim

theorem distinct_ends (g : SymmetricGraphs.Instance) (edge : Edge g.adjacent) : edge.val.1≠edge.val.2 :=
  fun same => (Nat.ne_of_lt edge.property.1) (congrArg Fin.val same)

/-- With fixed witness rows and at most two rows per element, each edge needs
    its own element and a distinct incidence in each endpoint row. -/
theorem two_user_minimum {u : Nat} (p : SubsetDuality.Instance) (has : Fin p.graph.n → Fin u → Bool)
    (same : Conflicts p.graph has) (limited : TwoUsers has) :
    let q : Instance := ⟨u,p.graph.n,has,p.bound⟩
    (incidence p).elements≤q.elements ∧ incidences (incidence p)≤incidences q := by
  classical
  let g := p.graph
  let edges := edgeEnumeration g.adjacent
  let q : Instance := ⟨u,g.n,has,p.bound⟩
  have witness (e : Edge g.adjacent) : ∃ i,has e.val.1 i=true ∧ has e.val.2 i=true :=
    (same _ _ (distinct_ends g e)).mpr e.property.2
  let label := fun e : Edge g.adjacent => Classical.choose (witness e)
  have supports (e : Edge g.adjacent) : has e.val.1 (label e)=true ∧ has e.val.2 (label e)=true :=
    Classical.choose_spec (witness e)
  have injective : Function.Injective label := by
    intro e f eq
    have end_member (v : Fin g.n) (seen : has v (label f)=true) : v=e.val.1 ∨ v=e.val.2 := by
      rw [← eq] at seen
      rcases limited (label e) e.val.1 e.val.2 v (supports e).1 (supports e).2 seen with h | h | h
      · exact (distinct_ends g e h).elim
      · exact Or.inl h.symm
      · exact Or.inr h.symm
    rcases end_member f.val.1 (supports f).1 with first | first <;>
      rcases end_member f.val.2 (supports f).2 with second | second
    · exact (distinct_ends g f (first.trans second.symm)).elim
    · exact Subtype.ext (Prod.ext first.symm second.symm)
    · have hv := congrArg Fin.val first
      have hw := congrArg Fin.val second
      have ef := e.property.1
      have ff := f.property.1
      omega
    · exact (distinct_ends g f (first.trans second.symm)).elim
  have distinctLabels : (edges.values.map label).Nodup :=
    edges.nodup.map label (fun e f different eq => different (injective eq))
  have used := distinctLabels.length_le_of_subset (l₂:=List.finRange u) (fun i _ => List.mem_finRange i)
  have countBound : (edgeList g).length≤u := by
    simpa only [List.length_map,List.length_finRange,edges,edgeEnumeration_length] using used
  let input := edges.product BooleanGadgets.boolEnumeration
  let cell := fun (t : Edge g.adjacent × Bool) =>
    (if t.2 then t.1.val.1 else t.1.val.2,label t.1)
  have cell_injective : Function.Injective cell := by
    rintro ⟨a,x⟩ ⟨b,y⟩ eq
    have edge : a=b := injective (congrArg Prod.snd eq)
    subst b
    have vertex := congrArg Prod.fst eq
    change (if x then a.val.1 else a.val.2)=(if y then a.val.1 else a.val.2) at vertex
    have bit : x=y := by
      cases x <;> cases y
      · rfl
      · exact (distinct_ends g a vertex.symm).elim
      · exact (distinct_ends g a vertex).elim
      · rfl
    exact Prod.ext rfl bit
  let cells := (List.finRange g.n).flatMap (fun a => (List.finRange u).map (fun i => (a,i)))
  let usedCells := cells.filter (fun x => has x.1 x.2)
  have includes : (input.values.map cell)⊆usedCells := by
    intro entry found
    obtain ⟨⟨e,b⟩,_,rfl⟩ := List.mem_map.mp found
    apply List.mem_filter.mpr
    refine ⟨?_,?_⟩
    · exact List.mem_flatMap.mpr ⟨_,List.mem_finRange _,List.mem_map.mpr ⟨_,List.mem_finRange _,rfl⟩⟩
    · cases b
      · exact (supports e).2
      · exact (supports e).1
  have distinctCells : (input.values.map cell).Nodup :=
    input.nodup.map cell (fun a b different eq => different (cell_injective eq))
  have many := distinctCells.length_le_of_subset includes
  have total : usedCells.length=incidences q := card_product _ _ _
  simp only [List.length_map,input,Enumeration.product_length,edges,edgeEnumeration_length,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil,total] at many
  constructor
  · exact countBound
  · rw [incidence_total,Nat.mul_comm 2]
    exact many

theorem triangle_free_minimum {u : Nat} (p : SubsetDuality.Instance) (has : Fin p.graph.n → Fin u → Bool)
    (same : Conflicts p.graph has) (noTriangle : TriangleFree p.graph) :
    let q : Instance := ⟨u,p.graph.n,has,p.bound⟩
    (incidence p).elements≤q.elements ∧ incidences (incidence p)≤incidences q :=
  two_user_minimum p has same (triangle_forces_two p.graph has same noTriangle)

end NPFormal.SetPackingBridge
