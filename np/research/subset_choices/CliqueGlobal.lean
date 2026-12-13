import CliqueLocal
import ChoiceRoutes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal
open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph
namespace CliqueCost

abbrev complement (q : SubsetDuality.Instance) := (graph .clique).map q
abbrev links (q : SubsetDuality.Instance) := GraphComplements.edgeCount (complement q).graph
abbrev size (q : SubsetDuality.Instance) := (complement q).graph.n

theorem partition (q : SubsetDuality.Instance) :
    links q + GraphComplements.edgeCount q.graph = pairs q.graph.n :=
  (GraphComplements.edge_partition q.graph).trans (FinitePairCounts.pairs_length _).symm

variable (p : CNF)
abbrev domain := List.finRange (clauses p).length
abbrev lengths (f : Family p) (j : Index p) := (f j).length
abbrev choices (f : Family p) := mass (domain p) (lengths p f)
abbrev between (f : Family p) := mass (PermutationMatrix.pairs (clauses p).length)
  (fun e => lengths p f e.1*lengths p f e.2)
abbrev forbidden (f : Family p) := mass (domain p) (fun j => mass (f j) pins)
abbrev edgesOf (f : Family p) := links (competing p f).output

/-- Edges split into the fixed pairs of variable blocks, the complete links
    between clause blocks and the allowed incidences on the variables. -/
theorem balance (f : Family p) :
    edgesOf p f + p.n + forbidden p f =
      pairs (p.n*2) + between p f + 2*p.n*choices p f := by
  have h := partition (competing p f).output
  rw [competingEdges] at h
  change edgesOf p f + (p.n+mass (domain p) (fun j => localEdges (f j)))=pairs (Nodes p f) at h
  rw [competingNodes,pairs_add,Nat.mul_comm p.n 2] at h
  have split : pairs (choices p f)=
      mass (domain p) (fun i => pairs (lengths p f i)) + between p f := by
    unfold between mass
    rw [CompactEdgeArithmetic.weighted_pairs]
    simpa only [choices,mass,List.map_map,Function.comp_def,domain] using
      within_cross ((domain p).map (lengths p f))
  have pinsSplit : mass (domain p) (fun j => localEdges (f j))=
      mass (domain p) (fun i => pairs (lengths p f i)) + forbidden p f := mass_add _ _ _
  rw [pinsSplit] at h
  change _=pairs (2*p.n)+pairs (choices p f)+2*p.n*choices p f at h
  rw [split] at h
  rw [Nat.mul_comm p.n 2]
  omega

def firstRows (k : Index p → Nat) : Family p := fun i => prefixRows (width p i) (k i)

def Dominates (a b : SubsetDuality.Instance) : Prop :=
  size a≤size b ∧ links a≤links b

theorem compare (a b : Family p)
    (bound : ∀ i,lengths p a i≤lengths p b i ∧
      mass (b i) pins+2*p.n*lengths p a i ≤ mass (a i) pins+2*p.n*lengths p b i) :
    Dominates (competing p a).output (competing p b).output := by
  have more : choices p a≤choices p b := mass_le _ _ _ (fun i _ => (bound i).1)
  have cross : between p a≤between p b := mass_le _ _ _ (fun q _ =>
    Nat.mul_le_mul (bound q.1).1 (bound q.2).1)
  have allowed := mass_le (domain p) _ _ (fun i _ => (bound i).2)
  rw [mass_add,mass_add,mass_mul,mass_mul] at allowed
  change forbidden p b+2*p.n*choices p a≤forbidden p a+2*p.n*choices p b at allowed
  change Nodes p a≤Nodes p b ∧ edgesOf p a≤edgesOf p b
  rw [competingNodes,competingNodes]
  have first := balance p a
  have second := balance p b
  exact ⟨Nat.add_le_add_left more _,by omega⟩

theorem minimum (k c : Index p → Nat) (f : Family p)
    (law : ∀ j,Covers (f j) (c j)) (le : ∀ j,k j≤c j) :
    Dominates (competing p (firstRows p k)).output (competing p f).output :=
  compare p _ _ (fun j => localOptimal _ (width_le p j) _ (law j) (le j))

theorem sameCost {a b : SubsetDuality.Instance} (v : a.graph.n=b.graph.n)
    (e : GraphComplements.edgeCount a.graph=GraphComplements.edgeCount b.graph) :
    size a=size b ∧ links a=links b := by
  have h := partition a
  rw [v,e] at h
  exact ⟨v,Nat.add_right_cancel (h.trans (partition b).symm)⟩

theorem transfer {a a' b : SubsetDuality.Instance}
    (eq : size a=size a' ∧ links a=links a') (h : Dominates a' b) : Dominates a b := by
  unfold Dominates
  rw [eq.1,eq.2]
  exact h

abbrev base := (layout p true 0).output

theorem plainCost :
    let a := (competing p (firstRows p (fun _ => 1))).output
    size (base p)=size a ∧ links (base p)=links a := by
  apply sameCost
  · rw [order]
    exact Eq.trans (congrArg (p.n*2+·) (mass_congr (domain p) (width p)
      (lengths p (firstRows p (fun _ => 1))) (fun j => by
        simp [lengths,firstRows,prefix_length]))) (competingNodes p _).symm
  · rw [edges,competingEdges]
    simp only [costs,prefixOne,firstRows,Nat.add_zero]

theorem decisionMinimum (f : Family p) (law : ∀ j w,
    (∃ a∈f j,holds a w=true) ↔ (List.finRange (width p j)).any w=true) :
    Dominates (base p) (competing p f).output :=
  transfer (plainCost p) (minimum p _ (fun _ => 1) f
    (fun j => fromSupport _ (law j)) (fun _ => Nat.le_refl _))

theorem exactMinimum (f : Family p) (law : ∀ j,Uniform (f j) 1) :
    Dominates (base p) (competing p f).output :=
  transfer (plainCost p) (minimum p _ (fun _ => 1) f
    (fun j => fromUniform _ (law j)) (fun _ => Nat.le_refl _))

end CliqueCost
end SubsetChoices
