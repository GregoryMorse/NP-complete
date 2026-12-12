import PartitionBinaryMinima
import PartitionNumericFrontier
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionNumericCube
open CliquePartitionWords (Instance problem)
open PartitionBinaryCNF (cap twoCodec)
open NumericILP (sumProblem knapsackProblem SumInstance KnapsackInstance)
open PartitionNumericFrontier (sumMetrics sackMetrics)

def zeroSum (n : Nat) : SumInstance :=
  SumFields.pack (fun _ : Fin n => 0) 0

def zeroWitnesses (n : Nat) : WitnessEquiv (Fin n → Bool) (Solutions sumProblem (zeroSum n)) where
  encode w := ⟨w,by
    change NumericILP.sumTruth (zeroSum n) w=true
    have allZero (xs : List (Fin n)) :
        LinearPairs.naturalValue xs (fun _ => 0) w=0 := by
      induction xs with
      | nil => rfl
      | cons i xs ih => simp [LinearPairs.naturalValue] at ih ⊢; exact ih
    simp [NumericILP.sumTruth,zeroSum,SumFields.pack,allZero]⟩
  decode w := w.val
  decode_encode _ := rfl
  encode_decode w := Subtype.ext (rfl : w.val=w.val)

theorem zero_fields (n : Nat) : (zeroSum n).itemBits=1 ∧ (zeroSum n).targetBits=1 := by
  have fits := SumFields.fields_minimum (fun _ : Fin n => 0) 0 1 1
    (by decide) (by decide) (fun _ => by decide) (by decide)
  have a := (zeroSum n).itemBitsPositive
  have t := (zeroSum n).targetBitsPositive
  change (zeroSum n).itemBits≤1 ∧ (zeroSum n).targetBits≤1 at fits
  omega

theorem sum_minimum_of_capacity {n : Nat} (p : SumInstance) (capacity : n≤p.n) :
    FiniteRouteFrontier.weak sumMetrics (zeroSum n) p=true := by
  have a : 1≤p.itemBits := p.itemBitsPositive
  have t : 1≤p.targetBits := p.targetBitsPositive
  have payload := Nat.add_le_add (Nat.mul_le_mul capacity a) t
  simp [FiniteRouteFrontier.weak,sumMetrics,SumFields.payload,(zero_fields n).1,(zero_fields n).2,
    a,t]
  refine ⟨capacity,?_⟩
  change n+1≤p.n*p.itemBits+p.targetBits
  simpa using payload

theorem sack_minimum_of_capacity {n : Nat} (p : KnapsackInstance) (capacity : n≤p.n) :
    FiniteRouteFrontier.weak sackMetrics (NumericILP.sumToKnapsack (zeroSum n)) p=true := by
  have w := p.weightBitsPositive
  have v := p.profitBitsPositive
  have c := p.capacityBitsPositive
  have g := p.goalBitsPositive
  have payload := Nat.add_le_add (Nat.mul_le_mul capacity (show 2≤p.weightBits+p.profitBits by omega))
    (show 2≤p.capacityBits+p.goalBits by omega)
  simp [FiniteRouteFrontier.weak,sackMetrics,NumericILP.sumToKnapsack,(zero_fields n).1,(zero_fields n).2,
    show 1≤p.weightBits by omega,show 1≤p.profitBits by omega,
    show 1≤p.capacityBits by omega,show 1≤p.goalBits by omega]
  refine ⟨capacity,?_⟩
  change n*2+1+1≤p.n*(p.weightBits+p.profitBits)+p.capacityBits+p.goalBits
  omega

theorem mask_capacity {n m : Nat} (lift : (Fin n → Bool) → (Fin m → Bool))
    (injective : Function.Injective lift) : n≤m := by
  let source := BitCodes.equivalence n
  let target := BitCodes.equivalence m
  exact (Nat.pow_le_pow_iff_right (by decide : 1<(2 : Nat))).mp <|
    FiniteGraphCounts.retained_vertices (fun i => target.encode (lift (source.decode i))) (fun _ _ h =>
      source.symm.encode_injective (injective (target.encode_injective h)))

theorem solution_capacity {n m : Nat} {good : (Fin m → Bool) → Prop}
    (codec : WitnessEquiv (Fin n → Bool) {w // good w}) : n≤m :=
  mask_capacity (fun w => (codec.encode w).val) (fun _ _ h => codec.encode_injective (Subtype.ext h))

def exact {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) :
    WitnessEquiv (Solutions problem p) (Solutions sumProblem (zeroSum (p.graph.n-1))) :=
  (twoCodec p sign two complete).trans (zeroWitnesses _)

theorem exact_sum_minimum {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (q : SumInstance)
    (codec : WitnessEquiv (Solutions problem p) (Solutions sumProblem q)) :
    FiniteRouteFrontier.weak sumMetrics (zeroSum (p.graph.n-1)) q=true :=
  sum_minimum_of_capacity q (solution_capacity ((twoCodec p sign two complete).symm.trans codec))

theorem exact_sack_minimum {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (q : KnapsackInstance)
    (codec : WitnessEquiv (Solutions problem p) (Solutions knapsackProblem q)) :
    FiniteRouteFrontier.weak sackMetrics (NumericILP.sumToKnapsack (zeroSum (p.graph.n-1))) q=true :=
  sack_minimum_of_capacity q (solution_capacity ((twoCodec p sign two complete).symm.trans codec))

/-- Every strict divisor admits at least two tags, hence one extra cube bit. -/
theorem strict_capacity {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) {m d : Nat} (strict : 1<d)
    {good : (Fin m → Bool) → Prop}
    (codec : WitnessEquiv (Solutions problem p × Fin d) {w // good w}) :
    p.graph.n-1+1≤m := by
  let fields := MatchingPartitions.bitsHead (p.graph.n-1)
  let words := (twoCodec p sign two complete).symm
  let tag := CliquePartitionCosts.tagBit d strict
  exact mask_capacity
    (fun bits => (codec.encode (words.encode (fields.encode bits).2,tag (fields.encode bits).1)).val)
    (fun a b same => by
      have h := codec.encode_injective (Subtype.ext same)
      apply fields.encode_injective
      exact Prod.ext (CliquePartitionCosts.tag_bit_injective d strict (congrArg Prod.snd h))
        (words.encode_injective (congrArg Prod.fst h)))

def factorTwo {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) :
    WitnessEquiv (Solutions problem p × Fin 2) (Solutions sumProblem (zeroSum (p.graph.n-1+1))) :=
  ((PartitionBinaryMinima.strict_attained p sign two complete).symm.trans
    (PartitionBinaryCNF.cubeWitnesses _).symm).trans (zeroWitnesses _)

theorem strict_sum_minimum {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (q : SumInstance) {d : Nat} (strict : 1<d)
    (codec : WitnessEquiv (Solutions problem p × Fin d) (Solutions sumProblem q)) :
    FiniteRouteFrontier.weak sumMetrics (zeroSum (p.graph.n-1+1)) q=true :=
  sum_minimum_of_capacity q (strict_capacity sign two complete strict codec)

theorem strict_sack_minimum {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (q : KnapsackInstance) {d : Nat} (strict : 1<d)
    (codec : WitnessEquiv (Solutions problem p × Fin d) (Solutions knapsackProblem q)) :
    FiniteRouteFrontier.weak sackMetrics (NumericILP.sumToKnapsack (zeroSum (p.graph.n-1+1))) q=true :=
  sack_minimum_of_capacity q (strict_capacity sign two complete strict codec)

theorem always_satisfiable {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) :
    Nonempty (Solutions problem p) ↔ Nonempty (Solutions sumProblem (zeroSum 0)) :=
  ⟨fun _ => ⟨(zeroWitnesses 0).encode Fin.elim0⟩,
   fun _ => ⟨(twoCodec p sign two complete).decode (fun _ => false)⟩⟩

theorem decision_minima (a : SumInstance) (b : KnapsackInstance) :
    FiniteRouteFrontier.weak sumMetrics (zeroSum 0) a=true ∧
    FiniteRouteFrontier.weak sackMetrics (NumericILP.sumToKnapsack (zeroSum 0)) b=true :=
  ⟨sum_minimum_of_capacity _ (Nat.zero_le _),sack_minimum_of_capacity _ (Nat.zero_le _)⟩

theorem exact_improves_registered_items {p : Instance} (sign : 0≤p.bound) (two : cap p=2)
    (complete : PartitionBinaryPlan.nonedges p.graph=[]) (r : PartitionNumericFrontier.Recipe) :
    p.graph.n-1 < ((PartitionNumericFrontier.subsetSum r).map p).n := by
  let pre := PartitionNumericFrontier.cnfPrefix r
  have h := PartitionBinaryMinima.exact_minimum p sign two complete (pre.map p) (pre.witnesses p)
  have enough : 2≤p.graph.n := two ▸ Nat.min_le_left _ _
  rw [PartitionNumericFrontier.subset_sum_items]
  simp only [SatSubsetSum.size]
  change p.graph.n-1 < (pre.map p).n*2 + _
  omega

end NPFormal.PartitionNumericCube
