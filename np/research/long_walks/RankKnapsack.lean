import CompleteWalkSAT
import RankThresholdWeights
import NPFormal.UnsignedFields
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankKnapsack
open NumericILP (KnapsackInstance knapsackProblem knapsackTruth)
open OrdinalBits (width)
open RankThresholdWeights (Plan Agrees compile)

def pack {n : Nat} (p : Plan n) : KnapsackInstance where
  n := n
  weights := p.weights
  profits _ := 0
  capacity := p.capacity
  goal := 0
  weightBits := UnsignedFields.field ((List.finRange n).map p.weights)
  profitBits := 1
  capacityBits := BinaryWidths.width p.capacity
  goalBits := 1
  weightBitsPositive := UnsignedFields.positive _
  profitBitsPositive := Nat.zero_lt_one
  capacityBitsPositive := BinaryWidths.positive _
  goalBitsPositive := Nat.zero_lt_one
  weightsFit i := UnsignedFields.fits _ _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
  profitsFit _ := by decide
  capacityFits := BinaryWidths.fits _
  goalFits := by decide

def emit (q : Nat) : KnapsackInstance := pack (RankThresholdWeights.cached (width q) (q-1)).1

theorem emit_eq (q : Nat) : emit q=pack (compile (width q) (q-1)) := by
  unfold emit
  rw [RankThresholdWeights.cached_eq]

theorem pack_valid {n : Nat} (p : Plan n) (w : Fin n → Bool) :
    knapsackTruth (pack p) w=true ↔ PartitionCore.weight p.weights w≤p.capacity := by
  change decide (PartitionCore.weight p.weights w≤p.capacity ∧
    0≤PartitionCore.weight (fun _ => 0) w)=true ↔ _
  rw [decide_eq_true_eq]
  exact ⟨And.left,fun h => ⟨h,Nat.zero_le _⟩⟩

theorem encode_value (n : Nat) (w : Fin n → Bool) :
    BitCodes.encode n w=LaminarRadix.wordValue n w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [BitCodes.encode,LaminarRadix.wordValue,ih]
    exact Nat.add_comm _ _

theorem rank_valid (q : Nat) (positive : 0<q) (w : Fin (width q) → Bool) :
    knapsackTruth (emit q) w=true ↔ LaminarRadix.packSum w<q := by
  have room := OrdinalBits.fits q
  change knapsackTruth (pack (RankThresholdWeights.cached (width q) (q-1)).1) w=true ↔ _
  rw [RankThresholdWeights.cached_eq]
  refine (pack_valid (compile (width q) (q-1)) w).trans
    ((RankThresholdWeights.semantics (width q) (q-1) (by omega) w).trans ?_)
  rw [LaminarRadix.packSum_eq_wordValue,← encode_value]
  omega

def code (q : Nat) (positive : 0<q) : WitnessEquiv (Fin q) (Solutions knapsackProblem (emit q)) :=
  (OrdinalBits.wordCode (width q) q (OrdinalBits.fits q)).trans
    ((WitnessEquiv.refl _).restrict _ _ (fun word => (rank_valid q positive word).symm))

def freeItem (p : KnapsackInstance) : KnapsackInstance where
  n := p.n+1
  weights := Fin.cases 0 p.weights
  profits := Fin.cases 0 p.profits
  capacity := p.capacity
  goal := p.goal
  weightBits := p.weightBits
  profitBits := p.profitBits
  capacityBits := p.capacityBits
  goalBits := p.goalBits
  weightBitsPositive := p.weightBitsPositive
  profitBitsPositive := p.profitBitsPositive
  capacityBitsPositive := p.capacityBitsPositive
  goalBitsPositive := p.goalBitsPositive
  weightsFit := Fin.cases (Nat.two_pow_pos _) p.weightsFit
  profitsFit := Fin.cases (Nat.two_pow_pos _) p.profitsFit
  capacityFits := p.capacityFits
  goalFits := p.goalFits

theorem free_valid (p : KnapsackInstance) (b : Bool) (w : Fin p.n → Bool) :
    knapsackTruth (freeItem p) (Fin.cases b w)=knapsackTruth p w := by
  have zero (a : Fin p.n → Nat) :
      PartitionCore.weight (Fin.cases 0 a) (Fin.cases b w)=PartitionCore.weight a w := by
    have h := PartitionCore.weight_cons (Fin.cases 0 a) b w
    cases b <;> simpa only [Fin.cases_zero,Fin.cases_succ,ite_true,ite_false,Bool.false_eq_true,
      Nat.zero_add] using h
  change decide (PartitionCore.weight (Fin.cases 0 p.weights) (Fin.cases b w)≤p.capacity ∧
    p.goal≤PartitionCore.weight (Fin.cases 0 p.profits) (Fin.cases b w))=
    decide (PartitionCore.weight p.weights w≤p.capacity ∧ p.goal≤PartitionCore.weight p.profits w)
  rw [zero,zero]

def freeCode (p : KnapsackInstance) :
    WitnessEquiv (Solutions knapsackProblem p × Fin 2) (Solutions knapsackProblem (freeItem p)) where
  encode a := by
    let b := WitnessEquiv.boolFin.decode a.2
    let word : Fin p.n → Bool := a.1.val
    refine ⟨Fin.cases b word,?_⟩
    change knapsackTruth (freeItem p) (Fin.cases b word)=true
    rw [free_valid]
    exact a.1.property
  decode w := by
    let word : Fin (p.n+1) → Bool := w.val
    let b := word 0
    let tail := fun i : Fin p.n => word i.succ
    have reconstruct : Fin.cases b tail=word := by
      funext i
      exact Fin.cases rfl (fun _ => rfl) i
    refine (⟨tail,?_⟩,WitnessEquiv.boolFin.encode b)
    change knapsackTruth p tail=true
    rw [← free_valid p b tail,reconstruct]
    exact w.property
  decode_encode a := by
    apply Prod.ext
    · exact Subtype.ext rfl
    · exact WitnessEquiv.boolFin.encode_decode a.2
  encode_decode w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact WitnessEquiv.boolFin.decode_encode (w.val (0 : Fin (p.n+1)))

def vector (p : KnapsackInstance) : List Nat :=
  [p.n,p.weightBits,p.profitBits,p.capacityBits,p.goalBits,
    p.n*(p.weightBits+p.profitBits)+p.capacityBits+p.goalBits]

def fields {n : Nat} (p : Plan n) : Nat × Nat :=
  (UnsignedFields.field ((List.finRange n).map p.weights),BinaryWidths.width p.capacity)

theorem emitted_vector (q : Nat) :
    let (a,b) := fields (compile (width q) (q-1))
    vector (emit q)=[width q,a,1,b,1,width q*(a+1)+b+1] := by
  simp only [emit_eq,fields,vector,pack]

theorem strict_vector (q : Nat) :
    let (a,b) := fields (compile (width q) (q-1))
    vector (freeItem (emit q))=[width q+1,a,1,b,1,(width q+1)*(a+1)+b+1] := by
  simp only [emit_eq,fields,vector,pack,freeItem]

theorem exact_items {q : Nat} (target : KnapsackInstance)
    (rank : WitnessEquiv (Fin q) (Solutions knapsackProblem target)) : width q≤target.n := by
  apply (OrdinalBits.width_le_iff _ _).mpr
  let words := BitCodes.equivalence target.n
  exact FiniteGraphCounts.retained_vertices (fun i => words.encode (rank.encode i).val) (fun _ _ h =>
    rank.encode_injective (Subtype.ext (words.encode_injective h)))

theorem strict_items {q : Nat} (positive : 0<q) (factor : Nat) (strict : 1<factor)
    (target : KnapsackInstance) (rank : WitnessEquiv (Fin q × Fin factor) (Solutions knapsackProblem target)) :
    width q+1≤target.n := by
  have room := (OrdinalBits.width_le_iff _ _).mp
    (exact_items target ((WitnessEquiv.finProduct q factor (by omega)).symm.trans rank))
  exact OrdinalBits.strict_width positive strict (by simpa only [Nat.mul_comm factor] using room)

theorem fixed_fields (q : Nat) (positive : 0<q) (target : Plan (width q))
    (correct : Agrees target (q-1)) (bw bc : Nat) (bw_pos : 0<bw) (bc_pos : 0<bc)
    (weights_fit : ∀ i,target.weights i<2^bw) (cap_fit : target.capacity<2^bc) :
    (emit q).weightBits≤bw ∧ (emit q).capacityBits≤bc := by
  rw [emit_eq]
  have room := OrdinalBits.fits q
  obtain ⟨each,cap,_⟩ := RankThresholdWeights.minimal (width q) (q-1) (by omega) target correct
  refine ⟨UnsignedFields.minimum _ _ bw_pos ?_,BinaryWidths.minimum _ _ bc_pos (Nat.lt_of_le_of_lt cap cap_fit)⟩
  intro value found
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp found
  exact Nat.lt_of_le_of_lt (each i) (weights_fit i)

theorem strict_fixed_fields (q : Nat) (positive : 0<q) (target : Plan (width q+1))
    (fixed : ∀ word,PartitionCore.weight target.weights word≤target.capacity ↔
      BitCodes.encode (width q) (fun i => word i.succ)≤q-1)
    (bw bc : Nat) (bw_pos : 0<bw) (bc_pos : 0<bc)
    (weights_fit : ∀ i,target.weights i<2^bw) (cap_fit : target.capacity<2^bc) :
    (freeItem (emit q)).weightBits≤bw ∧ (freeItem (emit q)).capacityBits≤bc := by
  let rest : Plan (width q) := ⟨fun i => target.weights i.succ,target.capacity⟩
  have correct : Agrees rest (q-1) := by
    intro w
    have h := fixed (Fin.cases false w)
    rw [PartitionCore.weight_cons] at h
    simpa only [Bool.false_eq_true,ite_false,Nat.zero_add,Fin.cases_succ,rest] using h
  exact fixed_fields q positive rest correct bw bc bw_pos bc_pos (fun i => weights_fit i.succ) cap_fit

def exact {P : Problem} (q : P.Instance → Nat) (positive : ∀ p : P.Instance,0<q p)
    (rank : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (q p))) :
    ParsimoniousReduction P knapsackProblem :=
  ⟨fun p => emit (q p),fun p => (rank p).trans (code (q p) (positive p))⟩

def strict {P : Problem} (r : ParsimoniousReduction P knapsackProblem) :
    UniformReduction P knapsackProblem where
  map p := freeItem (r.map p)
  factor _ := 2
  positive _ := by decide
  witnesses p := (((r.witnesses p).product (WitnessEquiv.refl (Fin 2))).trans (freeCode (r.map p))).symm

def decision {P : Problem} (q : P.Instance → Nat) (positive : ∀ p : P.Instance,0<q p)
    (rank : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (q p))) :
    DecisionReduction P knapsackProblem :=
  ⟨fun _ => emit 1,fun p => ⟨fun _ => ⟨(code 1 (by decide)).encode 0⟩,
    fun _ => ⟨(rank p).decode ⟨0,positive p⟩⟩⟩⟩

def path : ParsimoniousReduction CompleteWalkRank.pathProblem knapsackProblem :=
  exact (fun p => OrientedPermutationRank.count p.1) (fun p => OrientedPermutationRank.positive p.1)
    (fun p => CompleteWalkRank.pathRank p.2)

def cycle : ParsimoniousReduction CompleteWalkRank.cycleProblem knapsackProblem :=
  exact (fun p => OrientedPermutationRank.count p.1) (fun p => OrientedPermutationRank.positive p.1)
    (fun p => CompleteWalkRank.cycleRank p.2)

end NPFormal.RankKnapsack
