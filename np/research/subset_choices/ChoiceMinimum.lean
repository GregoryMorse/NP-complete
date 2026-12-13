import ChoiceSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph

/-- Competitors may use any list of partial assignments, including repeats.
    Each list occurrence is a distinct vertex. -/
abbrev Family (p : CNF) := (j : Index p) → List (Cube (width p j))
def competing (p : CNF) (f : Family p) : Plan where
  n := p.n
  m := (clauses p).length
  d j := (f j).length
  fits x y := accepts (b:=0) (row p y.1) ((f y.1).get y.2) x

theorem overIndices {A : Type} (xs : List A) (f : A → Nat) :
    mass (List.finRange xs.length) (fun i => f (xs.get i))=mass xs f := by
  have eq : (List.finRange xs.length).map xs.get=xs := by
    apply List.ext_getElem <;> simp
  unfold mass
  rw [← Function.comp_def,← List.map_map,eq]

theorem competingEdges (p : CNF) (f : Family p) :
    GraphComplements.edgeCount (competing p f).output.graph =
      p.n+mass (List.finRange (clauses p).length) (fun j => localEdges (f j)) := by
  rw [Plan.edges,Plan.rightMass,Nat.add_assoc]
  simp only [competing,← mass_add]
  apply congrArg (p.n+·)
  apply mass_congr
  intro j
  apply congrArg (pairs (f j).length+·)
  refine Eq.trans ?_ (overIndices (f j) pins)
  apply mass_congr
  intro k
  exact pinTally p 0 j _ (competing p f).lefts

abbrev Nodes (p : CNF) (f : Family p) := (competing p f).output.graph.n
abbrev Edges (p : CNF) (f : Family p) := GraphComplements.edgeCount (competing p f).output.graph

theorem competingNodes (p : CNF) (f : Family p) :
    Nodes p f=p.n*2+mass (List.finRange (clauses p).length) (fun j => (f j).length) :=
  congrArg (p.n*2+·) (SequentialSlots.size_eq_sum _ (fun j : Index p => (f j).length))

theorem accumulate (p : CNF) (unique : Bool) (f : Family p)
    (bounds : ∀ j,width p j≤(f j).length ∧
      localEdges (rows unique (width p j))≤localEdges (f j)) :
    sizes p 0≤Nodes p f ∧ costs p unique 0≤Edges p f := by
  unfold sizes costs Edges
  rw [competingNodes,competingEdges]
  exact ⟨Nat.add_le_add_left (mass_le _ _ _ (fun j _ => (bounds j).1)) _,
    Nat.add_le_add_left (mass_le _ _ _ (fun j _ => (bounds j).2)) _⟩

theorem decisionMinimum (p : CNF) (f : Family p)
    (no : ∀ j,excludesZero (f j))
    (cover : ∀ j i,∃ r∈f j,holds r (one i)=true) :
    sizes p 0≤Nodes p f ∧ costs p false 0≤Edges p f := by
  apply accumulate
  intro j
  have h := decision_size_optimum (f j) (no j) (cover j)
  rw [(decision_size _).1] at h
  exact h

theorem localMinimum {d c : Nat} (rs : List (Cube d)) (enough : 0<c) (h : Uniform rs c) :
    d≤rs.length ∧ localEdges (rows true d)≤localEdges rs := by
  have ⟨v,e⟩ := uniform_lower rs h
  have count : d≤rs.length := Nat.le_trans (by simpa using Nat.mul_le_mul_right d enough) v
  refine ⟨count,?_⟩
  rw [prefixOne]
  unfold localEdges
  rw [prefix_length,prefix_cost,Nat.one_mul,Nat.one_mul]
  exact Nat.add_le_add (choose_mono count) (Nat.le_trans (by simpa using Nat.mul_le_mul_right (d+(PermutationMatrix.pairs d).length) enough) e)

theorem exactMinimum (p : CNF) (f : Family p) (law : ∀ j,Uniform (f j) 1) :
    sizes p 0≤Nodes p f ∧ costs p true 0≤Edges p f :=
  accumulate _ _ _ (fun j => localMinimum _ (by decide : 0<1) (law j))

/-- Any disjoint tag graph with two distinct maximal independent sets has
    at least one edge. Maximum independent sets in particular are maximal. -/
def Maximal (g : SymmetricGraphs.Instance) (x : Fin g.n → Bool) : Prop :=
  VertexSubsets.independent g x ∧
    ∀ i,x i=false → ∃ j,i≠j ∧ g.adjacent i j=true ∧ x j=true

theorem tagMinimum (g : SymmetricGraphs.Instance)
    (two : ∃ x y,Maximal g x ∧ Maximal g y ∧ x≠y) :
    2≤g.n ∧ 1≤GraphComplements.edgeCount g := by
  obtain ⟨x,y,h,k,diff⟩ := two
  have someEdge : ∃ i j,i≠j ∧ g.adjacent i j=true := by
    by_cases h' : ∃ i,x i=false
    · obtain ⟨i,m⟩ := h'
      obtain ⟨j,a,b,_⟩ := h.2 i m
      exact ⟨i,j,a,b⟩
    by_cases k' : ∃ i,y i=false
    · obtain ⟨i,m⟩ := k'
      obtain ⟨j,a,b,_⟩ := k.2 i m
      exact ⟨i,j,a,b⟩
    exact False.elim (diff (by
      funext i
      cases u : x i
      · exact False.elim (h' ⟨i,u⟩)
      cases v : y i
      · exact False.elim (k' ⟨i,v⟩)
      rfl))
  obtain ⟨i,j,ne,hit⟩ := someEdge
  have different : i.val≠j.val := fun eq => ne (Fin.ext eq)
  refine ⟨by omega,?_⟩
  rcases Nat.lt_or_gt_of_ne different with h | h
  · exact List.length_pos_of_mem ((SetPackingBridge.edge_member g i j).mpr ⟨h,hit⟩)
  · exact List.length_pos_of_mem ((SetPackingBridge.edge_member g j i).mpr
      ⟨h,(g.symmetric _ _).trans hit⟩)

theorem plusTag (p : CNF) :
    sizes p 1=sizes p 0+2 ∧ costs p true 1=costs p true 0+1 := by
  unfold sizes costs
  omega

theorem strictMinimum (p : CNF) (f : Family p) (law : ∀ j,Uniform (f j) 1)
    (g : SymmetricGraphs.Instance) (two : ∃ x y,Maximal g x ∧ Maximal g y ∧ x≠y) :
    sizes p 1≤Nodes p f+g.n ∧ costs p true 1≤Edges p f+GraphComplements.edgeCount g := by
  obtain ⟨v,e⟩ := exactMinimum p f law
  obtain ⟨a,b⟩ := tagMinimum g two
  rw [(plusTag p).1,(plusTag p).2]
  exact ⟨Nat.add_le_add v a,Nat.add_le_add e b⟩

end SubsetChoices
