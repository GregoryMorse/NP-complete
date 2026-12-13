import CliqueSelect
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal
open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph
namespace CliqueCost

abbrev Target := SubsetDuality.problem .clique
abbrev exact : ParsimoniousReduction satProblem Target := plain.trans (graph .clique)

variable (p : CNF)

def rawEquiv (k : Choice p) :
    WitnessEquiv (Solutions IS (raw p k)) (Solutions satProblem p × Fin 2) := by
  cases k with
  | none =>
    exact (((layout p true 1).witnesses.symm.trans (uniquePicks p 1).symm).trans
      ((WitnessEquiv.refl _).product tag))
  | some i => exact doubleWitnesses p i

def inputGraph (k : Choice p) :=
  if ([] : List (Literal p.n))∈clauses p then SatIndependentSet.dead else raw p k

def selectedEquiv (k : Choice p) :
    WitnessEquiv (Solutions Target (complement (inputGraph p k)))
      (Solutions satProblem p × Fin 2) :=
  ((graph .clique).witnesses (inputGraph p k)).symm.trans (by
    unfold inputGraph
    split
    · next h =>
      have bad := fun x : Solutions satProblem p × Fin 2 => SatIndependentSet.impossible p h x.1
      exact ⟨fun y => (SatIndependentSet.deadImpossible y).elim,fun x => (bad x).elim,
        fun y => (SatIndependentSet.deadImpossible y).elim,fun x => (bad x).elim⟩
    · exact rawEquiv p k)

def pick (edgesFirst : Bool) : Choice p :=
  if edgesFirst then (select p).2 else (select p).1

def strict (edgesFirst : Bool) : UniformReduction satProblem Target where
  map q := complement (inputGraph q (pick q edgesFirst))
  factor _ := 2
  positive _ := by decide
  witnesses q := selectedEquiv q (pick q edgesFirst)

theorem coordinates (live : ([] : List (Literal p.n))∉clauses p) {v e : Nat}
    (h : Reaches p (select p) v e) :
    ((strict false).map p).graph.n≤v ∧
    GraphComplements.edgeCount ((strict true).map p).graph≤e := by
  have eq (b : Bool) : (strict b).map p=complement (raw p (pick p b)) := by
    change complement (inputGraph p (pick p b))=_
    rw [inputGraph,ite_eq_right live]
  rw [eq,eq]
  exact minimize p h

theorem internalMinimum (live : ([] : List (Literal p.n))∉clauses p)
    (f : Family p) (c : Index p → Nat) (pos : ∀ i,0<c i)
    (law : ∀ i,Uniform (f i) (c i)) (strictly : ∃ j,2≤c j) :
    ((strict false).map p).graph.n≤Nodes p f ∧
    GraphComplements.edgeCount ((strict true).map p).graph≤edgesOf p f :=
  coordinates p live (coverInternal p live f c pos law strictly)

theorem externalMinimum (live : ([] : List (Literal p.n))∉clauses p)
    (f : Family p) (law : ∀ i,Uniform (f i) 1) (t extra : Nat) (two : 2≤t) :
    ((strict false).map p).graph.n≤Nodes p f+t ∧
    GraphComplements.edgeCount ((strict true).map p).graph≤edgesOf p f+t*Nodes p f+extra :=
  coordinates p live (coverExternal p live f law t extra two)

theorem contradictionCase (dead : ([] : List (Literal p.n))∈clauses p) (b : Bool) :
    exact.map p=complement SatIndependentSet.dead ∧
    (strict b).map p=complement SatIndependentSet.dead := by
  change complement (output p true 0)=_ ∧ complement (inputGraph p (pick p b))=_
  rw [output,inputGraph,ite_eq_left dead,ite_eq_left dead]
  exact ⟨rfl,rfl⟩

theorem plainMinimum (live : ([] : List (Literal p.n))∉clauses p)
    (f : Family p) (law : ∀ j,Covers (f j) 1) :
    (exact.map p).graph.n≤Nodes p f ∧
      GraphComplements.edgeCount (exact.map p).graph≤edgesOf p f := by
  have eq : exact.map p=complement (base p) := by
    change complement (output p true 0)=_
    rw [output,ite_eq_right live]
  rw [eq]
  exact transfer (plainCost p) (minimum p _ _ f law (fun _ => Nat.le_refl _))

section
variable {S : Problem} (before : ParsimoniousReduction S NumericRoutes.threeSatProblem)

def route (b : Bool) := (before.trans forget).toUniform.trans (strict b)

theorem routeCount (b : Bool) (x : S.Instance)
    [BEq (Solutions S x)] [LawfulBEq (Solutions S x)]
    (a : Enumeration (Solutions S x)) (z : Enumeration (Solutions Target ((route before b).map x))) :
    z.values.length=2*a.values.length ∧ z.values.length/2=a.values.length := by
  rw [Nat.mul_comm]
  exact ⟨uniform_count_eq ((route before b).witnesses x) a z,
    uniform_count_recover ((route before b).witnesses x) ((route before b).positive x) a z⟩
end

end CliqueCost
end SubsetChoices
