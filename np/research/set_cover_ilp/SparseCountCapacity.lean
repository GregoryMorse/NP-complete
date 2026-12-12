import SetCoverILP
import NPFormal.ILPCountBounds
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SparseBoundedSets
open VertexSubsets

/-- No listed sets and a bound that excludes just the full selection. -/
def source (n : Nat) : SetInstance :=
  ⟨n,0,fun _ r => Fin.elim0 r,(n : Int)-1⟩

def truth (n : Nat) (w : Fin n → Bool) : Bool :=
  decide ((chosen w : Int) ≤ (n : Int)-1)

theorem truth_iff (n : Nat) (w : Fin n → Bool) : Hits (source n) w ↔ truth n w = true := by
  have vacuous : ∀ r : Fin 0, ∃ u, w u = true ∧ (source n).incidence u r = true :=
    fun r => Fin.elim0 r
  constructor
  · intro valid
    exact decide_eq_true valid.1
  · intro valid
    exact ⟨of_decide_eq_true valid,vacuous⟩

theorem complemented_or (n : Nat) (w : Fin n → Bool) :
    truth n w = true ↔ ORFamily.source n (negate w) = true := by
  rw [truth,decide_eq_true_eq,SetCoverILP.chosen_card,ORFamily.source,FiniteRegions.any_positive]
  change (card w : Int) ≤ (n : Int)-1 ↔ 0 < card (negate w)
  have full := complement_card w
  omega

def complementWitness (n : Nat) : WitnessEquiv (Fin n → Bool) (Fin n → Bool) :=
  ⟨negate,negate,negate_negate,negate_negate⟩

theorem source_count (n : Nat) : CountCubes.count (truth n) = 2^n-1 := by
  classical
  let exactEquiv := (complementWitness n).restrict
    (fun w => truth n w = true) (fun w => ORFamily.source n w = true) (complemented_or n)
  have yes := witness_count_eq exactEquiv
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (truth n))
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (ORFamily.source n))
  rw [← ORFamily.source_count n]
  simpa only [FiniteModels.filterEnumeration_length,CountCubes.count] using yes

def minimumWitnesses (n : Nat) :
    WitnessEquiv (Solutions hittingProblem (source n))
      (Solutions BinaryILP.problem (ILPCountBounds.negativeOR n)) :=
  (complementWitness n).restrict _ _ fun w => by
    change Hits (source n) w ↔ ILPCountBounds.truth (ILPCountBounds.negativeOR n) (negate w) = true
    have same := ILPCountBounds.negative_truth n (negate w)
    exact (truth_iff n w).trans ((complemented_or n w).trans
      (Iff.of_eq (congrArg (fun b : Bool => b = true) same.symm)))

theorem exact_attainment (n : Nat) :
    ILPCountBounds.models (ILPCountBounds.negativeOR n) = CountCubes.count (truth n) ∧
      BinaryILP.payload (ILPCountBounds.negativeOR n) = n+1 :=
  ⟨(ILPCountBounds.negative_count n).trans (source_count n).symm,
    (ILPCountBounds.negative_parameters n).2.2.2.2.2⟩

theorem decision_zero_payload (n : Nat) (positive : 0 < n) :
    ((∃ w, Hits (source n) w) ↔
      ∃ w, BinaryILP.accepts BinaryILP.trueInstance w) ∧
      BinaryILP.payload BinaryILP.trueInstance = 0 := by
  have selected : Hits (source n) (fun _ => false) := by
    refine (truth_iff n _).mpr (decide_eq_true ?_)
    change (chosen (fun _ : Fin n => false) : Int) ≤ (n : Int)-1
    rw [SetCoverILP.chosen_card]
    have none : card (fun _ : Fin n => false) = 0 := by
      simp [card,FiniteRegions.card]
    rw [none]
    omega
  exact ⟨⟨fun _ => ⟨BinaryILP.emptyWord,BinaryILP.true_accepts _⟩,fun _ => ⟨_,selected⟩⟩,
    BinaryILP.true_parameters.2.2.2.2.2⟩

/-- Any dense Boolean ILP equal in count or related by positive integer
    division needs at least one full coefficient row of length n. -/
theorem dense_payload_lower (n : Nat) (p : BinaryILP.Instance) (q : Nat)
    (large : 2 ≤ n) (positive : 0 < q)
    (counts : ILPCountBounds.models p = CountCubes.count (truth n) * q) :
    n ≤ p.n ∧ 1 ≤ p.rows.length ∧ n+1 ≤ BinaryILP.payload p := by
  rw [source_count] at counts
  have bound := ILPCountBounds.vector_lower p n q large positive counts
  exact ⟨bound.1,bound.2.1,bound.2.2.2.2⟩

theorem strict_lower (n : Nat) (p : BinaryILP.Instance) (q : Nat)
    (large : 2 ≤ n) (strict : 1 < q)
    (counts : ILPCountBounds.models p = CountCubes.count (truth n) * q) :
    n+1 ≤ p.n ∧ n+2 ≤ BinaryILP.payload p := by
  rw [source_count] at counts
  have bound := ILPCountBounds.strict_vector_lower p n q large strict counts
  exact ⟨bound.1,bound.2.2.2.2⟩

def minimumStrictWitnesses (n : Nat) :
    WitnessEquiv (Solutions hittingProblem (source n) × Bool)
      (Solutions BinaryILP.problem (ILPCountBounds.strictOR n)) :=
  ((minimumWitnesses n).product (WitnessEquiv.refl Bool)).trans
    (ILPCountBounds.strictWitnesses n)

theorem strict_attainment (n : Nat) :
    ILPCountBounds.models (ILPCountBounds.strictOR n) = CountCubes.count (truth n) * 2 ∧
      BinaryILP.payload (ILPCountBounds.strictOR n) = n+2 := by
  rw [source_count]
  exact ⟨ILPCountBounds.strict_count n,(ILPCountBounds.strict_parameters n).2.2.2.2.2⟩

end NPFormal.SparseBoundedSets
