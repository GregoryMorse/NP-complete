import RankKnapsack
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.RankKnapsackFactor
open NumericILP (KnapsackInstance knapsackProblem)
open OrdinalBits (width)
open RankKnapsack (emit)

def counted {P : Problem} (q : P.Instance → Nat) (positive : ∀ p : P.Instance,0<q p)
    (rank : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (q p)))
    (factor : Nat) (strict : 1<factor) : UniformReduction P knapsackProblem where
  map p := emit (q p*factor)
  factor _ := factor
  positive _ := by omega
  witnesses p := (((rank p).product (WitnessEquiv.refl (Fin factor))).trans
    ((WitnessEquiv.finProduct (q p) factor (by omega)).trans
      (RankKnapsack.code (q p*factor) (Nat.mul_pos (positive p) (by omega))))).symm

def payload (p : KnapsackInstance) : Nat :=
  p.n*(p.weightBits+p.profitBits)+p.capacityBits+p.goalBits

theorem payload_lower (p : KnapsackInstance) : 2*p.n+2≤payload p := by
  have item : p.n*2≤p.n*(p.weightBits+p.profitBits) :=
    Nat.mul_le_mul_left _ (by have := p.weightBitsPositive; have := p.profitBitsPositive; omega)
  have := p.capacityBitsPositive
  have := p.goalBitsPositive
  unfold payload
  omega

theorem exact_vector : RankKnapsack.vector (emit 2520)=[12,5,1,6,1,79] := by decide +kernel

theorem factor13_vector : RankKnapsack.vector (emit (2520*13))=[15,1,1,4,1,35] := by decide +kernel

theorem small_factors : ∀ i : Fin 27, 1<i.val → 35≤payload (emit (2520*i.val)) := by decide +kernel

theorem small_factors_unique :
    ∀ i : Fin 27, 1<i.val → payload (emit (2520*i.val))≤35 → i.val=13 := by decide +kernel

/-- Every factor outside the finite replay has at least seventeen items,
    and the four positive field widths already force a higher payload. -/
theorem large_factors (factor : Nat) (large : 27≤factor) :
    36≤payload (emit (2520*factor)) := by
  have size : 17≤(emit (2520*factor)).n := by
    change 17≤width (2520*factor)
    apply Nat.le_of_not_gt
    intro few
    have fit := (OrdinalBits.width_le_iff (2520*factor) 16).mp (by omega)
    omega
  have bound := payload_lower (emit (2520*factor))
  omega

theorem attained : payload (emit (2520*13))=35 :=
  congrArg (fun tape : List Nat => tape[5]!) factor13_vector

theorem factor13_minimum (factor : Nat) (strict : 1<factor) :
    payload (emit (2520*13))≤payload (emit (2520*factor)) := by
  rw [attained]
  by_cases small : factor<27
  · exact small_factors ⟨factor,small⟩ strict
  · have bound := large_factors factor (by omega)
    omega

theorem factor13_unique (factor : Nat) (strict : 1<factor)
    (best : payload (emit (2520*factor))≤35) : factor=13 := by
  by_cases small : factor<27
  · exact small_factors_unique ⟨factor,small⟩ strict best
  · have bound := large_factors factor (by omega)
    omega

theorem factor13_fixed_decoder (factor : Nat) (strict : 1<factor)
    (p : KnapsackInstance) (sameItems : p.n=width (2520*factor))
    (decoder : ∀ (word : Fin p.n → Bool),PartitionCore.weight p.weights word≤p.capacity ↔
      BitCodes.encode p.n word≤2520*factor-1) :
    payload (emit (2520*13))≤payload p := by
  apply Nat.le_trans (factor13_minimum factor strict)
  cases p with
  | mk n weights profits capacity goal bw bp bc bg bw_pos bp_pos bc_pos bg_pos
      weights_fit profits_fit cap_fit goal_fit =>
    change n=width (2520*factor) at sameItems
    subst n
    have agree : RankThresholdWeights.Agrees ⟨weights,capacity⟩ (2520*factor-1) := decoder
    obtain ⟨weight_le,capacity_le⟩ := RankKnapsack.fixed_fields (2520*factor) (by omega)
      ⟨weights,capacity⟩ agree bw bc bw_pos bc_pos weights_fit cap_fit
    have profits_one : (emit (2520*factor)).profitBits=1 := rfl
    have goal_one : (emit (2520*factor)).goalBits=1 := rfl
    have combined := Nat.mul_le_mul_left (width (2520*factor))
      (Nat.add_le_add weight_le (show (emit (2520*factor)).profitBits≤bp by omega))
    unfold payload
    rw [goal_one]
    change width (2520*factor)*((emit (2520*factor)).weightBits+(emit (2520*factor)).profitBits)+
      (emit (2520*factor)).capacityBits+1≤width (2520*factor)*(bw+bp)+bc+bg
    omega

end NPFormal.RankKnapsackFactor
