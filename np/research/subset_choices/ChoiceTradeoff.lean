import ChoiceMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal

open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph

/-- Charging the extra cost of any one clause is enough for the
    single-bit lower bound. No uniformity across clauses is needed. -/
theorem oneExtra {d c : Nat} (rs : List (Cube d)) (live : 0<d)
    (strict : 2≤c) (law : Uniform rs c) :
    d+d≤rs.length ∧ localEdges (rows true d)+2≤localEdges rs := by
  obtain ⟨v,e⟩ := uniform_lower rs law
  have count := Nat.le_trans (Nat.mul_le_mul_right d strict) v
  have more := Nat.le_trans (Nat.mul_le_mul_right _ strict) e
  have inc : pairs d + d ≤ pairs rs.length := by
    unfold pairs
    rw [← FinitePairCounts.pairs_succ]
    exact choose_mono (by omega)
  rw [rowCost]
  change 2*(d+pairs d)≤mass rs pins at more
  refine ⟨by omega,?_⟩
  change _≤pairs rs.length+mass rs pins
  simp only [↓reduceIte]
  omega

theorem massGap {A : Type} (xs : List A) (f g : A → Nat)
    (le : ∀ i,f i≤g i) (j : A) (mem : j∈xs) (a : Nat) (gap : f j+a≤g j) :
    mass xs f+a≤mass xs g := by
  induction xs with
  | nil => contradiction
  | cons i xs ih =>
    simp only [mass,List.map_cons,List.sum_cons] at *
    rcases List.mem_cons.mp mem with h | h
    · subst i
      have tail := mass_le xs f g (fun k _ => le k)
      unfold mass at tail
      omega
    · have h₁ := le i
      have h₂ := ih h
      omega

/-- Compare the compiler's free bit with *all* positive per-clause
    multiplicities, even when the local covers are unrelated. -/
theorem internalCost (p : CNF) (f : Family p) (c : Index p → Nat)
    (pos : ∀ i,0<c i) (law : ∀ i,Uniform (f i) (c i))
    (j : Index p) (live : 0<width p j) (strict : 2≤c j) :
    sizes p 0+width p j≤Nodes p f ∧ costs p true 1+1≤Edges p f := by
  have base (i : Index p) := localMinimum _ (pos i) (law i)
  obtain ⟨v,e⟩ := oneExtra _ live strict (law j)
  have vs := massGap (List.finRange (clauses p).length) (width p) (fun i => (f i).length)
    (fun i => (base i).1) j (List.mem_finRange j) (width p j) v
  have es := massGap (List.finRange (clauses p).length)
    (fun i => localEdges (rows true (width p i))) (fun i => localEdges (f i))
    (fun i => (base i).2) j (List.mem_finRange j) 2 e
  rw [competingNodes,(plusTag p).2]
  unfold Edges
  rw [competingEdges]
  unfold sizes costs
  omega

theorem noUnit (p : CNF) (f : Family p) (c : Index p → Nat)
    (pos : ∀ i,0<c i) (law : ∀ i,Uniform (f i) (c i))
    (j : Index p) (wide : 2≤width p j) (strict : 2≤c j) :
    sizes p 1≤Nodes p f ∧ costs p true 1<Edges p f := by
  obtain ⟨v,e⟩ := internalCost p f c pos law j (by omega) strict
  rw [(plusTag p).1]
  exact ⟨Nat.le_trans (Nat.add_le_add_left wide _) v,e⟩

theorem duplicateUnit :
    Uniform (prefixRows 1 2) 2 ∧
    (prefixRows 1 2).length=(rows true 1).length+1 ∧
    localEdges (prefixRows 1 2)=localEdges (rows true 1)+2 :=
  ⟨prefix_uniform _ _,by decide,by decide⟩

end SubsetChoices
