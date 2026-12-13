import ChoiceCopies
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open FiniteRegions LocalTupleGraph OrCubeBounds LocalTupleClauses

def multiplicity {m : Nat} (u j : Fin m) := if u=j then 2 else 1

theorem multPos {m : Nat} (u j : Fin m) : 0<multiplicity u j := by
  unfold multiplicity
  split <;> decide

def singleTag {m : Nat} (u : Fin m) :
    WitnessEquiv ((j : Fin m) → Fin (multiplicity u j)) (Fin 2) where
  encode t := Fin.cast (ite_eq_left rfl : multiplicity u u=2) (t u)
  decode k j :=
    if h : u=j then Fin.cast (ite_eq_left h : multiplicity u j=2).symm k
    else ⟨0,multPos u j⟩
  decode_encode t := by
    funext j
    apply Fin.ext
    by_cases h : u=j
    · subst j
      simp; rfl
    · rw [dite_eq_right h]
      have one : multiplicity u j=1 := ite_eq_right h
      have inside := (t j).isLt
      omega
  encode_decode k := by apply Fin.ext; simp; rfl

variable (p : CNF) (u : Index p)
abbrev doubled := copied p (multiplicity u) (multPos u)

def doubleWitnesses :
    WitnessEquiv (Solutions IS (doubled p u)) (Solutions satProblem p × Fin 2) :=
  (copiedWitnesses p _ (multPos u)).trans ((WitnessEquiv.refl _).product (singleTag u))

def contribution (d c : Nat) := pairs (d*c)+c*(d+pairs d)

theorem contributionOne (d : Nat) :
    contribution d 1=localEdges (rows true d) := by
  rw [rowCost]
  simp [contribution,Nat.add_assoc]

theorem contributionTwo (d : Nat) :
    contribution d 2=contribution d 1+2*(d*d) := by
  unfold contribution
  rw [Nat.mul_two,pairs_add,Nat.mul_one]
  have h := pairs_twice d
  omega

theorem copyVector (c : Index p → Nat) (pos : ∀ i,0<c i) :
    vector (copied p c pos)=
    (p.n*2+mass (List.finRange (clauses p).length) (fun i => width p i*c i),
     p.n+mass (List.finRange (clauses p).length) (fun i => contribution (width p i) (c i)),
     ((p.n+(clauses p).length : Nat) : Int)) := by
  have ⟨v,e⟩ := (layout p true 0).cloneSizes c pos
  refine Prod.ext v (Prod.ext (e.trans ?_) rfl)
  apply congrArg (p.n+·)
  apply mass_congr
  intro i
  exact congrArg (fun z => pairs (width p i*c i)+c i*z) (rowPins p i)

theorem doubleVector :
    vector (doubled p u)=(sizes p 0+width p u,costs p true 0+2*(width p u*width p u),
      ((p.n+(clauses p).length : Nat) : Int)) := by
  have v (j : Index p) : width p j*multiplicity u j =
      width p j+(if u=j then width p j else 0) := by
    by_cases h : u=j <;> simp [multiplicity,h,Nat.mul_two]
  have e (j : Index p) : contribution (width p j) (multiplicity u j) =
      localEdges (rows true (width p j))+(if u=j then 2*(width p j*width p j) else 0) := by
    by_cases h : u=j <;> simp [multiplicity,h,contributionTwo,contributionOne]
  unfold doubled
  rw [copyVector,mass_congr _ _ _ v,mass_congr _ _ _ e,mass_add,mass_add,
    blockMass u (width p),blockMass u (fun i => 2*(width p i*width p i))]
  simp only [sizes,costs,Nat.add_zero,Nat.add_assoc]

/-- The unit-clause layout is the smallest internal tag on the conflict graph. -/
abbrev unitGraph (_h : width p u=1) := doubled p u
variable (h : width p u=1)

def unitWitnesses :
    WitnessEquiv (Solutions IS (unitGraph p u h)) (Solutions satProblem p × Fin 2) :=
  doubleWitnesses p u

theorem unitVector :
    vector (unitGraph p u h)=(sizes p 0+1,costs p true 0+2,((p.n+(clauses p).length : Nat) : Int)) := by
  unfold unitGraph
  rw [doubleVector,h]

theorem unitDominates (f : Family p) (c : Index p → Nat)
    (pos : ∀ i,0<c i) (law : ∀ i,Uniform (f i) (c i))
    (j : Index p) (live : 0<width p j) (strict : 2≤c j) :
    (unitGraph p u h).graph.n≤Nodes p f ∧
      GraphComplements.edgeCount (unitGraph p u h).graph≤Edges p f := by
  have eq := unitVector p u h
  unfold vector at eq
  obtain ⟨v,e⟩ := internalCost p f c pos law j live strict
  rw [(plusTag p).2] at e
  rw [(Prod.mk.inj eq).1,(Prod.mk.inj (Prod.mk.inj eq).2).1]
  omega

end SubsetChoices
