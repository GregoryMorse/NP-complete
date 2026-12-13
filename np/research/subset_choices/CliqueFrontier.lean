import CliqueStrict
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal
open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph
namespace CliqueCost

variable (p : CNF)

theorem capacity (u : Index p) : 3*width p u ≤ size (base p) := by
  have enough := massGap (domain p) (fun _ => 0) (width p) (fun _ => Nat.zero_le _)
    u (List.mem_finRange u) (width p u) (by omega)
  have vars := width_le p u
  change _≤(layout p true 0).output.graph.n
  rw [order]
  unfold sizes
  unfold domain at enough
  omega

/-- On the feasible range 3b ≤ V, the edge cost of duplicating a block
    is strictly increasing with its width. -/
theorem increasing {a b v e x y : Nat} (cap : 3*b≤v) (small : a<b)
    (first : x+2*(a*a)=e+pairs a+v*a)
    (second : y+2*(b*b)=e+pairs b+v*b) : x<y := by
  obtain ⟨r,h⟩ := Nat.exists_eq_add_of_le (Nat.le_of_lt small)
  subst b
  have paid := Nat.mul_le_mul_right r cap
  have gain : 0<r*r := Nat.mul_pos (by omega) (by omega)
  rw [pairs_add] at second
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm r a] at second paid
  omega

theorem narrower (u j : Index p) (le : width p u≤width p j) :
    Dominates (doubled p u) (doubled p j) := by
  obtain ⟨v,e⟩ := doubleCost p u
  obtain ⟨w,f⟩ := doubleCost p j
  unfold Dominates
  rw [v,w]
  refine ⟨Nat.add_le_add_left le _,?_⟩
  rcases Nat.eq_or_lt_of_le le with h|h
  · rw [h] at e
    omega
  · exact Nat.le_of_lt (increasing (capacity p j) h e f)

def Shortest (u : Index p) : Prop := ∀ j,width p u≤width p j

theorem narrowest (u : Index p) (least : Shortest p u)
    (f : Family p) (c : Index p → Nat) (pos : ∀ i,0<c i)
    (law : ∀ i,Uniform (f i) (c i)) (strict : ∃ j,2≤c j) :
    Dominates (doubled p u) (competing p f).output := by
  obtain ⟨j,h⟩ := strict
  have a := narrower p u j (least j)
  have b := internal p f c pos law j h
  exact ⟨Nat.le_trans a.1 b.1,Nat.le_trans a.2 b.2⟩

theorem shortWins (u : Index p) (present : 0<width p u) (h : width p u≤2) :
    size (doubled p u)≤size (free p) ∧ links (doubled p u)<links (free p) := by
  have cap := capacity p u
  obtain ⟨v,e⟩ := doubleCost p u
  rw [v,(freeCost p).1,(freeCost p).2]
  rcases (by omega : width p u=1 ∨ width p u=2) with w|w
  · rw [w,show pairs 1=0 from rfl] at e; omega
  · rw [w,show pairs 2=1 from rfl] at e; omega

theorem three (u : Index p) (h : width p u=3) :
    size (free p)<size (doubled p u) ∧
    (links (doubled p u)<links (free p) ↔ size (base p)<15) ∧
    (links (doubled p u)=links (free p) ↔ size (base p)=15) := by
  obtain ⟨v,e⟩ := doubleCost p u
  rw [h,show pairs 3=3 from rfl] at e
  rw [v,(freeCost p).1,(freeCost p).2]
  omega

theorem four (u : Index p) (h : width p u=4) :
    size (free p)<size (doubled p u) ∧
    (links (doubled p u)<links (free p) ↔ size (base p)<13) ∧
    (links (doubled p u)=links (free p) ↔ size (base p)=13) := by
  obtain ⟨v,e⟩ := doubleCost p u
  rw [h,show pairs 4=6 from rfl] at e
  rw [v,(freeCost p).1,(freeCost p).2]
  omega

theorem wide (u : Index p) (h : 5≤width p u) :
    size (free p)<size (doubled p u) ∧ links (free p)<links (doubled p u) := by
  obtain ⟨v,e⟩ := doubleCost p u
  have cap := capacity p u
  have key := pairs_twice (width p u)
  have baseWidth : 3*(width p u*width p u)≥15*width p u := by
    have le := Nat.mul_le_mul_right (width p u) h
    omega
  have diff := Nat.mul_le_mul_right (width p u-2) cap
  rw [Nat.mul_sub,Nat.mul_sub,Nat.mul_assoc] at diff
  have left := Nat.mul_le_mul_left (3*width p u) (by omega : 2≤width p u)
  have right := Nat.mul_le_mul_left (size (base p)) (by omega : 2≤width p u)
  rw [v,(freeCost p).1,(freeCost p).2]
  omega

end CliqueCost
end SubsetChoices
