import NPFormal.Witness

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RoutePortfolio

/-- Incoming edges are pairs of (previous relation, primitive ID).
    Enumerate walks backwards, storing the primitive word in execution order. -/
abbrev Incoming := Nat → List (Nat × Nat)

def words (ins : Incoming) (s t : Nat) : Nat → List (List Nat)
  | 0 => if s = t then [[]] else []
  | k+1 => (if s = t then [[]] else []) ++
      (ins t).flatMap fun e => (words ins s e.1 k).map fun w => w ++ [e.2]

def Admitted (ins : Incoming) (s t : Nat) : Nat → List Nat → Prop
  | 0, w => s = t ∧ w = []
  | k+1, w => (s = t ∧ w = []) ∨
      ∃ e ∈ ins t, ∃ v, Admitted ins s e.1 k v ∧ v ++ [e.2] = w

theorem words_iff (ins : Incoming) (s t k : Nat) (w : List Nat) :
    w ∈ words ins s t k ↔ Admitted ins s t k w := by
  induction k generalizing t w with
  | zero => by_cases h : s = t <;> simp [words, Admitted, h]
  | succ k ih =>
    by_cases h : s = t
    · subst t
      simp [words, Admitted, List.mem_flatMap, List.mem_map, ih]
    · simp [words, Admitted, h, List.mem_flatMap, List.mem_map, ih]

abbrev Price := Nat × Nat

def Beats (a b : Price) : Prop :=
  a.1 ≤ b.1 ∧ a.2 ≤ b.2 ∧ (a.1 < b.1 ∨ a.2 < b.2)

instance (a b : Price) : Decidable (Beats a b) := by unfold Beats; infer_instance

/-- Equal-priced routes stay distinct. -/
def frontier (costs : List Price) : List Nat :=
  (costs.zipIdx.filter fun p => !(costs.any fun a => decide (Beats a p.1))).map Prod.snd

theorem frontier_iff (costs : List Price) (i : Nat) :
    i ∈ frontier costs ↔ ∃ p, costs[i]? = some p ∧ ∀ a ∈ costs, ¬Beats a p := by
  simp [frontier, List.mem_map, List.mem_filter, List.mem_zipIdx_iff_getElem?,
    Prod.exists]

/-- Every rejected point has a retained dominator, including for prices
    that are monotone but neither additive nor strictly increasing. -/
theorem frontier_complete (costs : List Price) (p : Price) (hp : p ∈ costs) :
    ∃ i ∈ frontier costs, ∃ a, costs[i]? = some a ∧ a.1 ≤ p.1 ∧ a.2 ≤ p.2 := by
  by_cases h : ∀ a ∈ costs, ¬Beats a p
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hp
    exact ⟨i,(frontier_iff _ _).mpr ⟨p,hi,h⟩,p,hi,Nat.le_refl _,Nat.le_refl _⟩
  · simp at h
    obtain ⟨x₀,y₀,ha,better⟩ := h
    let a : Price := (x₀,y₀)
    obtain ⟨i,hi,b,hb,x,y⟩ := frontier_complete costs a ha
    exact ⟨i,hi,b,hb,Nat.le_trans x better.1,Nat.le_trans y better.2.1⟩
termination_by p.1 + p.2
decreasing_by unfold Beats at better; omega

theorem price_minimum (costs : List Price) (price : Price → Nat)
    (mono : ∀ a b : Price, a.1 ≤ b.1 → a.2 ≤ b.2 → price a ≤ price b)
    (i : Nat) (a : Price) (hi : i ∈ frontier costs) (attains : costs[i]? = some a)
    (best : ∀ j ∈ frontier costs, ∀ b, costs[j]? = some b → price a ≤ price b) :
    i ∈ frontier costs ∧ a ∈ costs ∧ ∀ p ∈ costs, price a ≤ price p := by
  refine ⟨hi, List.mem_iff_getElem?.mpr ⟨i,attains⟩, ?_⟩
  intro p hp
  obtain ⟨j,hj,b,hb,x,y⟩ := frontier_complete costs p hp
  exact Nat.le_trans (best j hj b hb) (mono b p x y)

/-- Choose using the instance alone. The very same index must be used
    for both directions of the witness equivalence. -/
def switch {P Q : Problem} {ι : Type} (plans : ι → ParsimoniousReduction P Q)
    (choose : P.Instance → ι) : ParsimoniousReduction P Q where
  map x := (plans (choose x)).map x
  witnesses x := (plans (choose x)).witnesses x

theorem adaptive_minimum {P Q : Problem} {ι : Type}
    (plans : ι → ParsimoniousReduction P Q) (choose : P.Instance → ι)
    (price : P.Instance → ι → Nat)
    (best : ∀ x j, price x (choose x) ≤ price x j) :
    (∀ x w, ∃ y, ((switch plans choose).witnesses x).decode y = w ∧
      ∀ z, ((switch plans choose).witnesses x).decode z = w → z = y) ∧
    ∀ other : P.Instance → ι, ∀ x, price x (choose x) ≤ price x (other x) := by
  refine ⟨?_, fun other x => best x (other x)⟩
  intro x w
  exact ((switch plans choose).witnesses x).unique_fiber w

end NPFormal.RoutePortfolio
