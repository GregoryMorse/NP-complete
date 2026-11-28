import NPFormal.WeightedCosts
import NPFormal.BinaryWidths
import NPFormal.TraversalNeighbors
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.WeightedTours
open PermutationMatrix HamiltonianMatrix FiniteRegions

structure Instance where
  n : Nat
  weight : Fin n → Fin n → Nat
  budget : Nat
  weightBits : Nat
  budgetBits : Nat
  weightBitsPositive : 0<weightBits
  budgetBitsPositive : 0<budgetBits
  weightsFit : ∀ u v, weight u v<2^weightBits
  budgetFits : budget<2^budgetBits
  symmetric : ∀ u v, weight u v=weight v u
  diagonal : ∀ u, weight u u=0

def cost (g : Instance) (p : Permutation g.n) : Nat :=
  mass (List.finRange g.n) (fun i => g.weight (p.val i) (p.val (next i)))

def Valid (g : Instance) (large : 3≤g.n) (p : Permutation g.n) : Prop :=
  Rooted (by omega) p.val ∧ cost g p≤g.budget ∧ Oriented (by omega) p.val

def accepts (g : Instance) (p : Permutation g.n) : Prop :=
  if large : 3≤g.n then Valid g large p else False

def problem : Problem where
  Instance := Instance
  Witness g := Permutation g.n
  valid := accepts

def pairs (g : Instance) : Nat := g.n*(g.n-1)/2
def payload (g : Instance) : Nat := pairs g*g.weightBits+g.budgetBits

theorem small_source (g : Instance) (small : ¬3≤g.n) (w : Solutions problem g) : False := by
  have valid := w.property
  change accepts g w.val at valid
  simp [accepts,small] at valid

theorem cost_lower (g : Instance) (large : 2≤g.n) (p : Permutation g.n) (base : Nat)
    (minimum : ∀ u v, u≠v → base≤g.weight u v) : g.n*base≤cost g p := by
  have lower : ∀ i ∈ List.finRange g.n, base≤g.weight (p.val i) (p.val (next i)) := by
    intro i _
    apply minimum
    intro same
    exact next_ne large i (p.property.1 _ _ same).symm
  simpa only [cost,List.length_finRange] using WeightedCosts.lower_bound (List.finRange g.n) _ base lower

theorem cost_tight (g : Instance) (large : 2≤g.n) (p : Permutation g.n) (base : Nat)
    (minimum : ∀ u v, u≠v → base≤g.weight u v) :
    cost g p≤g.n*base ↔ ∀ i, g.weight (p.val i) (p.val (next i))=base := by
  have lower : ∀ i ∈ List.finRange g.n, base≤g.weight (p.val i) (p.val (next i)) := by
    intro i _
    apply minimum
    intro same
    exact next_ne large i (p.property.1 _ _ same).symm
  simpa only [cost,List.length_finRange,List.mem_finRange,forall_const] using
    WeightedCosts.tight (List.finRange g.n) _ base lower

theorem below_minimum (g : Instance) (base : Nat)
    (minimum : ∀ u v, u≠v → base≤g.weight u v) (small : g.budget<g.n*base)
    (w : Solutions problem g) : False := by
  by_cases large : 3≤g.n
  · have valid := w.property
    change accepts g w.val at valid
    have ordinary : Valid g large w.val := by simpa [WeightedTours.accepts,large] using valid
    have lower := cost_lower g (by omega) w.val base minimum
    have upper := ordinary.2.1
    omega
  · exact small_source g large w

def support (g : Instance) (base : Nat) : HamiltonianEncoding.Instance :=
  ⟨g.n,false,fun u v => u != v && decide (g.weight u v=base)⟩

theorem support_traversal (g : Instance) (large : 2≤g.n) (p : Permutation g.n) (base : Nat) :
    Traversal (support g base).adjacent p.val ↔ ∀ i, g.weight (p.val i) (p.val (next i))=base := by
  constructor
  · intro valid i
    have edge := valid i
    change (p.val i != p.val (next i)) && decide (g.weight (p.val i) (p.val (next i))=base)=true at edge
    simp only [Bool.and_eq_true,decide_eq_true_eq] at edge
    exact edge.2
  · intro valid i
    have different : p.val i≠p.val (next i) := by
      intro same
      exact next_ne large i (p.property.1 _ _ same).symm
    change (p.val i != p.val (next i)) && decide (g.weight (p.val i) (p.val (next i))=base)=true
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨bne_iff_ne.mpr different,valid i⟩

theorem tight_support (g : Instance) (base : Nat)
    (minimum : ∀ u v, u≠v → base≤g.weight u v) (budget : g.budget=g.n*base) (p : Permutation g.n) :
    accepts g p ↔ HamiltonianEncoding.accepts (support g base) p := by
  by_cases large : 3≤g.n
  · have sourceForm : accepts g p ↔ Valid g large p := by simp [WeightedTours.accepts,large]
    have targetForm : HamiltonianEncoding.accepts (support g base) p ↔
        HamiltonianMatrix.Valid (support g base).adjacent false large p := by
      simp [HamiltonianEncoding.accepts,support,large]
    rw [sourceForm,targetForm]
    constructor
    · intro valid
      refine ⟨valid.1,?_,fun _ => valid.2.2⟩
      apply (support_traversal g (by omega) p base).mpr
      apply (cost_tight g (by omega) p base minimum).mp
      simpa only [budget] using valid.2.1
    · intro valid
      refine ⟨valid.1,?_,valid.2.2 rfl⟩
      rw [budget]
      exact (cost_tight g (by omega) p base minimum).mpr
        ((support_traversal g (by omega) p base).mp valid.2.1)
  · simp [WeightedTours.accepts,HamiltonianEncoding.accepts,support,large]

structure TightInstance where
  data : Instance
  base : Nat
  minimum : ∀ u v, u≠v → base≤data.weight u v
  budget : data.budget=data.n*base

def tightProblem : Problem where
  Instance := TightInstance
  Witness g := Permutation g.data.n
  valid g p := accepts g.data p

def tightReduction : ParsimoniousReduction tightProblem HamiltonianEncoding.problem where
  map g := support g.data g.base
  witnesses g := {
    encode w := ⟨w.val,(tight_support g.data g.base g.minimum g.budget w.val).mp w.property⟩
    decode w := ⟨w.val,(tight_support g.data g.base g.minimum g.budget w.val).mpr w.property⟩
    decode_encode _ := rfl
    encode_decode _ := rfl }

end NPFormal.WeightedTours
