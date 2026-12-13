import CliqueGlobal
import ChoiceUnit
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal
open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph
namespace CliqueCost

variable (p : CNF)

theorem copyCost (c : Index p → Nat) (pos : ∀ i,0<c i) :
    let a := (competing p (firstRows p c)).output
    size (copied p c pos)=size a ∧ links (copied p c pos)=links a := by
  obtain ⟨v,e⟩ := Prod.mk.inj (copyVector p c pos)
  have cost := (Prod.mk.inj e).1
  apply sameCost
  · apply v.trans
    refine Eq.trans ?_ (competingNodes p _).symm
    apply congrArg (p.n*2+·)
    apply mass_congr
    intro j
    rw [firstRows,prefix_length,Nat.mul_comm]
  · apply cost.trans
    rw [competingEdges]
    apply congrArg (p.n+·)
    apply mass_congr
    intro j
    unfold contribution localEdges firstRows
    rw [prefix_length,prefix_cost,Nat.mul_comm (width p j) (c j)]
    rfl

theorem uniformMinimum (c : Index p → Nat) (pos : ∀ i,0<c i)
    (f : Family p) (law : ∀ i,Uniform (f i) (c i)) :
    Dominates (copied p c pos) (competing p f).output :=
  transfer (copyCost p c pos)
    (minimum p c c f (fun i => fromUniform _ (law i)) (fun _ => Nat.le_refl _))

theorem internal (f : Family p) (c : Index p → Nat) (pos : ∀ i,0<c i)
    (law : ∀ i,Uniform (f i) (c i)) (u : Index p) (strict : 2≤c u) :
    Dominates (doubled p u) (competing p f).output := by
  apply transfer (copyCost p _ (multPos u))
  apply minimum p _ c f (fun i => fromUniform _ (law i))
  intro i
  by_cases eq : u=i
  · subst i; simpa [multiplicity] using strict
  · rw [multiplicity,ite_eq_right eq]; exact pos i

abbrev free := (layout p true 1).output

theorem freeCost :
    size (free p)=size (base p)+2 ∧ links (free p)=links (base p)+2*size (base p) := by
  have v : (free p).graph.n=(base p).graph.n+2 := by
    unfold free base
    rw [order,order,(plusTag p).1]
  have e : GraphComplements.edgeCount (free p).graph=GraphComplements.edgeCount (base p).graph+1 := by
    unfold free base
    rw [edges,edges,(plusTag p).2]
  have sum := partition (free p)
  rw [v,e,pairs_add,show pairs 2=1 from rfl] at sum
  have old := partition (base p)
  refine ⟨v,?_⟩
  change _=links (base p)+2*(base p).graph.n
  omega

/-- Two vertices with no internal compatibility edge are least among
    detached tags. The join to the old graph costs one complete rectangle. -/
theorem external (f : Family p) (law : ∀ i,Uniform (f i) 1) (t extra : Nat) (two : 2≤t) :
    size (free p)≤Nodes p f+t ∧ links (free p)≤edgesOf p f+t*Nodes p f+extra := by
  obtain ⟨v,e⟩ := exactMinimum p f law
  change size (base p)≤Nodes p f at v
  change links (base p)≤edgesOf p f at e
  rw [(freeCost p).1,(freeCost p).2]
  exact ⟨Nat.add_le_add v two,Nat.le_trans (Nat.add_le_add e (Nat.mul_le_mul two v))
    (Nat.le_add_right _ _)⟩

/-- Additive form of the edge increment. It avoids any need to assume
    that a difference of two natural numbers has the intended sign. -/
theorem doubleCost (u : Index p) :
    size (doubled p u)=size (base p)+width p u ∧
    links (doubled p u)+2*(width p u*width p u)=
      links (base p)+pairs (width p u)+size (base p)*width p u := by
  have v : (doubled p u).graph.n=(base p).graph.n+width p u := by
    unfold base
    rw [order]
    exact (Prod.mk.inj (doubleVector p u)).1
  have e : GraphComplements.edgeCount (doubled p u).graph =
      GraphComplements.edgeCount (base p).graph+2*(width p u*width p u) := by
    unfold base
    rw [edges]
    exact (Prod.mk.inj (Prod.mk.inj (doubleVector p u)).2).1
  have sum := partition (doubled p u)
  rw [v,e,pairs_add] at sum
  have old := partition (base p)
  refine ⟨v,?_⟩
  change _=links (base p)+pairs (width p u)+(base p).graph.n*width p u
  omega

end CliqueCost
end SubsetChoices
