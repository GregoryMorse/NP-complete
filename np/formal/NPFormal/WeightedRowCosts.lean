import NPFormal.ClausalFrontend
import NPFormal.LayoutCosts
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.WeightedRowCosts

def vector (helpers clauses occurrences : Nat) : Fin 3 → Nat :=
  fun i => if i.val = 0 then helpers else if i.val = 1 then clauses else occurrences
def extra (three : Bool) (h : Nat) : Nat := if three then h-3 else 0
def direct (three : Bool) (h : Nat) : Fin 3 → Nat :=
  vector (extra three h) (1+3*extra three h) (h+6*extra three h)
def arithmetic (q w z : Nat) : Fin 3 → Nat :=
  vector (3*(q*w)+(w-1)) (10*(q*w)+3*(w-1)+z) (30*(q*w)+7*(w-1)+2*z)

theorem direct_dominance (three : Bool) (h q w z : Nat) (nonempty : 0<h)
    (support : h≤q) (positiveWidth : 0<w) : LayoutCosts.Below (direct three h) (arithmetic q w z) := by
  have enough : q≤q*w := by
    have bound := Nat.mul_le_mul_left q (show 1≤w by omega)
    simpa only [Nat.mul_one] using bound
  have helpers : extra three h≤h := by cases three <;> simp [extra]
  intro i
  by_cases first : i.val=0 <;> by_cases second : i.val=1 <;>
    simp [direct,arithmetic,vector,first,second] <;> omega

theorem direct_width (h : Nat) : min h 3≤3 := Nat.min_le_right _ _

theorem retained_support {n : Nat} (r : BinaryILP.Row n) (positive : 0<RowClauseBridge.degree r) :
    (RowClauseBridge.emittedClause r).length≤BinaryILP.rowNonzeros r := by
  change (((List.finRange n).filter (WeightedClause.heavy (RowClauseBridge.weights r)
    (RowClauseBridge.degree r).toNat)).map _).length≤_
  rw [List.length_map]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange n).filter _)
  intro i member
  have source := List.mem_filter.mp member
  have large : (RowClauseBridge.degree r).toNat≤RowClauseBridge.weights r i := of_decide_eq_true source.2
  have nonzero : r.coefficient i≠0 := by
    intro zero
    have weightZero : RowClauseBridge.weights r i=0 := by
      simp [RowClauseBridge.weights,RowNormalization.weight,zero]
    omega
  exact List.mem_filter.mpr ⟨source.1,by simpa using nonzero⟩

theorem aggregate_dominance (n : Nat) (smallShared largeShared : Fin 3 → Nat)
    (small large : Fin n → Fin 3 → Nat) (shared : LayoutCosts.Below smallShared largeShared)
    (blocks : ∀ i, LayoutCosts.Below (small i) (large i)) :
    LayoutCosts.Below (LayoutCosts.total n 3 smallShared small) (LayoutCosts.total n 3 largeShared large) :=
  LayoutCosts.aggregate_lower n 3 smallShared largeShared small large shared blocks

end NPFormal.WeightedRowCosts
