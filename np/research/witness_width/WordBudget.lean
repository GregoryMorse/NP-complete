import NPFormal.FiniteModels
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.WitnessWidth

/-- Only the *ordinary* candidate witness is a word. The instance, verifier,
and maps are arbitrary. No input coordinate has to survive a reduction. -/
structure Space where
  problem : Problem
  bits : problem.Instance → Nat
  words : ∀ i, WitnessEquiv (problem.Witness i) (Fin (bits i) → Bool)

namespace Space

variable (s : Space)

def allWords (i : s.problem.Instance) : Enumeration (s.problem.Witness i) :=
  (CanonicalColumns.columns _).map (s.words i).symm

noncomputable def solutions (i : s.problem.Instance) : Enumeration (Solutions s.problem i) := by
  classical
  let test (w : s.problem.Witness i) := decide (s.problem.valid i w)
  let e := (WitnessEquiv.refl _).restrict (fun w => test w=true) (s.problem.valid i)
    (fun _ => decide_eq_true_iff)
  exact (FiniteModels.filterEnumeration (s.allWords i) test).map e

noncomputable def count (i : s.problem.Instance) := (s.solutions i).values.length

theorem capacity (i : s.problem.Instance) : s.count i ≤ 2^s.bits i := by
  unfold count solutions
  simp only [Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length]
  apply Nat.le_trans (List.length_filter_le _ _)
  simp only [allWords,Enumeration.map,List.length_map,CanonicalColumns.columns_length,Nat.le_refl]

theorem full_iff (i : s.problem.Instance) :
    s.count i = 2^s.bits i ↔ ∀ w,s.problem.valid i w := by
  classical
  have length : (s.allWords i).values.length=2^s.bits i := by
    simp only [allWords,Enumeration.map,List.length_map,CanonicalColumns.columns_length]
  unfold count solutions
  simp only [Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length]
  rw [← length,List.length_filter_eq_length_iff]
  exact ⟨fun h w => of_decide_eq_true (h w ((s.allWords i).complete w)),
    fun h w _ => decide_eq_true (h w)⟩

def Saturated := ∀ n : Nat,∃ i, s.bits i=n ∧ s.count i=2^n

theorem saturate (f : Nat → s.problem.Instance) (size : ∀ n,s.bits (f n)=n)
    (all : ∀ n w,s.problem.valid (f n) w) : s.Saturated :=
  fun n => ⟨f n,size n,((s.full_iff _).mpr (all n)).trans (congrArg (2^·) (size n))⟩

end Space

/-- A constructive upper bound. The factor and size are properties of the
actual reduction. The bound is preserved under composition. -/
structure Plan (s t : Space) (d : Nat) where
  reduction : UniformReduction s.problem t.problem
  factor : ∀ i, reduction.factor i=2^d
  upper : ∀ i, t.bits (reduction.map i)≤s.bits i+d

theorem floor {t : Space} {n : Nat} {j : t.problem.Instance}
    (h : 2^n≤t.count j) : n≤t.bits j := by
  apply Nat.le_of_not_gt
  intro tooFew
  exact Nat.not_lt_of_le (Nat.le_trans h (t.capacity j)) (Nat.pow_lt_pow_right (by decide : 1<2) tooFew)

namespace Plan
variable {s t u : Space} {d e : Nat}

def exact (r : ParsimoniousReduction s.problem t.problem)
    (upper : ∀ i, t.bits (r.map i)≤s.bits i) : Plan s t 0 :=
  ⟨r.toUniform,fun _ => rfl,upper⟩

def thenDo (a : Plan s t d) (b : Plan t u e) : Plan s u (d+e) where
  reduction := a.reduction.trans b.reduction
  factor i := by rw [UniformReduction.trans_factor,a.factor,b.factor,Nat.pow_add]
  upper i := by
    have h := b.upper (a.reduction.map i)
    exact Nat.le_trans h (Nat.le_trans (Nat.add_le_add_right (a.upper i) e) (Nat.le_of_eq (Nat.add_assoc ..)))

theorem counts (a : Plan s t d) (i : s.problem.Instance) :
    t.count (a.reduction.map i)=s.count i*2^d := by
  classical
  exact (uniform_count_eq (a.reduction.witnesses i) (s.solutions i)
    (t.solutions _)).trans (congrArg (s.count i * ·) (a.factor i))

theorem inherit_full (a : Plan s t 0) (h : s.Saturated) : t.Saturated := by
  intro n
  obtain ⟨i,hi,full⟩ := h n
  have hits := a.counts i
  rw [full,Nat.pow_zero,Nat.mul_one] at hits
  exact ⟨a.reduction.map i,Nat.le_antisymm (Nat.le_trans (a.upper i) (Nat.le_of_eq hi))
    (floor (Nat.le_of_eq hits.symm)),hits⟩

/-- Exact optimum for the maximum output word length by input word
length. On one input per length every target with at least the required
count pays this price, with no restriction on how it was produced. -/
def Optimal (a : Plan s t d) : Prop :=
  (∀ i,t.bits (a.reduction.map i)≤s.bits i+d ∧
       t.count (a.reduction.map i)=s.count i*2^d) ∧
  ∀ n,∃ i, s.bits i=n ∧ s.count i=2^n ∧ t.bits (a.reduction.map i)=n+d ∧
    ∀ j,s.count i*2^d≤t.count j → n+d≤t.bits j

theorem optimal (a : Plan s t d) (h : s.Saturated) : a.Optimal := by
  refine ⟨fun i => ⟨a.upper i,a.counts i⟩,?_⟩
  intro n
  obtain ⟨i,hi,full⟩ := h n
  have lower (j : t.problem.Instance) (many : s.count i*2^d≤t.count j) : n+d≤t.bits j := by
    rw [full,← Nat.pow_add] at many
    exact floor many
  have upper := a.upper i
  rw [hi] at upper
  exact ⟨i,hi,full,Nat.le_antisymm upper (lower _ (Nat.le_of_eq (a.counts i).symm)),lower⟩

/-- For d=1 this includes *every* strict integer divisor, even one
chosen as a function of the input. -/
theorem arbitrary_divisor (a : Plan s t d) (h : a.Optimal) (n : Nat) :
    ∃ i,s.bits i=n ∧ ∀ j q, 2^d≤q → t.count j=s.count i*q →
        t.bits (a.reduction.map i)≤t.bits j := by
  obtain ⟨i,hi,_,attain,lower⟩ := h.2 n
  refine ⟨i,hi,fun j q le eq => ?_⟩
  rw [attain]
  exact lower j (eq.symm ▸ Nat.mul_le_mul_left _ le)

end Plan
end NPFormal.WitnessWidth
