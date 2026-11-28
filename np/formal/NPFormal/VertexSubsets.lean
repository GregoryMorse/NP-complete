import NPFormal.GraphComplements
import NPFormal.FiniteRegions
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.VertexSubsets
open GraphComplements

def negate {n : Nat} (w : Fin n → Bool) := fun i => !(w i)
def card {n : Nat} (w : Fin n → Bool) := FiniteRegions.card (List.finRange n) w

theorem negate_negate {n : Nat} (w : Fin n → Bool) : negate (negate w)=w := by
  funext i
  simp [negate]

theorem complement_card {n : Nat} (w : Fin n → Bool) : card (negate w)+card w=n := by
  change FiniteRegions.card (List.finRange n) (fun i => !(w i))+FiniteRegions.card (List.finRange n) w=n
  simpa only [List.length_finRange] using FiniteRegions.card_complement (List.finRange n) w

def independent (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) : Prop :=
  ∀ u v, u≠v → g.adjacent u v=true → ¬(w u=true ∧ w v=true)

def clique (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) : Prop :=
  ∀ u v, u≠v → w u=true → w v=true → g.adjacent u v=true

def cover (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) : Prop :=
  ∀ u v, u≠v → g.adjacent u v=true → w u=true ∨ w v=true

theorem independent_complement_clique (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) :
    independent g w ↔ clique (complement g) w := by
  constructor
  · intro valid u v different selectedU selectedV
    cases edge : g.adjacent u v with
    | false =>
      change (if u=v then false else !(g.adjacent u v))=true
      rw [ite_eq_right different,edge]
      rfl
    | true => exact False.elim (valid u v different edge ⟨selectedU,selectedV⟩)
  · intro valid u v different edge both
    have negative := valid u v different both.1 both.2
    simp [complement,different,edge] at negative

theorem clique_complement_independent (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) :
    clique g w ↔ independent (complement g) w := by
  constructor
  · intro valid u v different edge both
    have positive := valid u v different both.1 both.2
    simp [complement,different,positive] at edge
  · intro valid u v different selectedU selectedV
    cases edge : g.adjacent u v with
    | true => rfl
    | false =>
      have positive : (complement g).adjacent u v=true := by simp [complement,different,edge]
      exact False.elim (valid u v different positive ⟨selectedU,selectedV⟩)

theorem cover_negate_independent (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) :
    cover g w ↔ independent g (negate w) := by
  constructor
  · intro valid u v different edge both
    rcases valid u v different edge with first | last
    · simpa [negate,first] using both.1
    · simpa [negate,last] using both.2
  · intro valid u v different edge
    cases first : w u with
    | true => exact Or.inl rfl
    | false =>
      cases last : w v with
      | true => exact Or.inr rfl
      | false =>
        exact False.elim (valid u v different edge ⟨by simp [negate,first],by simp [negate,last]⟩)

theorem threshold_duality {n : Nat} (w : Fin n → Bool) (k : Int) :
    (card w : Int)≤k ↔ (n : Int)-k≤(card (negate w) : Int) := by
  have sum := complement_card w
  omega

end NPFormal.VertexSubsets
