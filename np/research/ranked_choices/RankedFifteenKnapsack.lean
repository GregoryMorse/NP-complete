import KnapsackDisjoint
import RankedFifteenFrontier
import WalkKnapsackPayload
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.RankedFifteenKnapsack
open RankedFifteenBounds (amount positive)
open KnapsackDisjoint (Layout)
open NumericILP (KnapsackInstance knapsackProblem)
open WalkKnapsackPayload (Models)
open RankKnapsackFactor (payload)

def layout (b : Nat) : Layout := ⟨0,4,b,0,1⟩

def emit (b : Nat) : KnapsackInstance := KnapsackDisjoint.emit (layout b)

theorem live (b : Nat) : 0<KnapsackDisjoint.profitChoices (layout b) := by
  change 0<KnapsackDisjoint.profitChoices (layout 0)
  decide +kernel

theorem size (b : Nat) : KnapsackDisjoint.size (layout b)=amount b := by
  change KnapsackDisjoint.weightChoices (layout 0) *
    KnapsackDisjoint.profitChoices (layout 0) * 2^b=15*2^b
  rw [show KnapsackDisjoint.weightChoices (layout 0) *
    KnapsackDisjoint.profitChoices (layout 0)=15 by decide +kernel]

def rank (b : Nat) : WitnessEquiv (Fin (amount b)) (Solutions knapsackProblem (emit b)) :=
  (WitnessEquiv.finCast (size b).symm).trans (KnapsackDisjoint.rank _ (live b))

def exact {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P knapsackProblem :=
  ⟨fun p => emit (b p),fun p => (source p).trans (rank (b p))⟩

def strict {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P knapsackProblem := RankKnapsack.strict (exact b source)

def decision {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    DecisionReduction P knapsackProblem :=
  RankKnapsack.decision (fun p => amount (b p)) (fun p => positive (b p)) source

theorem exact_count (b : Nat) : Models (emit b)=amount b :=
  WalkKnapsackPayload.models_of_equiv _ _ (rank b)

theorem strict_count (b : Nat) : Models (RankKnapsack.freeItem (emit b))=amount b*2 :=
  WalkKnapsackPayload.models_of_equiv _ _
    (((WitnessEquiv.finProduct (amount b) 2 (by decide)).symm.trans
      ((rank b).product (WitnessEquiv.refl (Fin 2)))).trans (RankKnapsack.freeCode _))

private theorem goal_one (b : Nat) : (emit b).goalBits=1 := by
  change BinaryWidths.width 1=1
  decide +kernel

theorem exact_vector (b : Nat) : RankKnapsack.vector (emit b)=[b+4,1,1,1,1,2*b+10] := by
  unfold RankKnapsack.vector
  rw [goal_one]
  change [4+b,1,1,1,1,(4+b)*2+1+1]=_
  rw [show 4+b=b+4 by omega,show (b+4)*2+1+1=2*b+10 by omega]

theorem strict_vector (b : Nat) :
    RankKnapsack.vector (RankKnapsack.freeItem (emit b))=[b+5,1,1,1,1,2*b+12] := by
  unfold RankKnapsack.vector
  change [4+b+1,1,1,1,(emit b).goalBits,(4+b+1)*2+1+(emit b).goalBits]=_
  rw [goal_one,show 4+b+1=b+5 by omega,show (b+5)*2+1+1=2*b+12 by omega]

theorem decision_vector : RankKnapsack.vector (RankKnapsack.emit 1)=[0,1,1,1,1,2] := by
  decide +kernel

theorem width (b : Nat) : OrdinalBits.width (amount b)=b+4 := by
  apply Nat.le_antisymm
  · apply (OrdinalBits.width_le_iff _ _).mpr
    rw [amount,Nat.pow_add]
    omega
  · apply Nat.le_of_not_gt
    intro few
    have h := (OrdinalBits.width_le_iff (amount b) (b+3)).mp (by omega)
    rw [amount,Nat.pow_add] at h
    have pos := Nat.two_pow_pos b
    omega

def Below (p q : KnapsackInstance) : Prop :=
  p.n≤q.n ∧ p.weightBits≤q.weightBits ∧ p.profitBits≤q.profitBits ∧
    p.capacityBits≤q.capacityBits ∧ p.goalBits≤q.goalBits ∧ payload p≤payload q

theorem below_of_one_bits (p q : KnapsackInstance) (n : p.n≤q.n)
    (hw : p.weightBits=1) (hp : p.profitBits=1) (hc : p.capacityBits=1) (hg : p.goalBits=1) :
    Below p q := by
  have lower := RankKnapsackFactor.payload_lower q
  refine ⟨n,hw.symm ▸ q.weightBitsPositive,hp.symm ▸ q.profitBitsPositive,
    hc.symm ▸ q.capacityBitsPositive,hg.symm ▸ q.goalBitsPositive,?_⟩
  rw [payload,hw,hp,hc,hg]
  omega

/-- Every target with the same model count is in the comparison class. -/
theorem exact_minimum (b : Nat) (p : KnapsackInstance) (models : Models p=amount b) :
    Below (emit b) p := by
  have cap := CountCubes.count_le (NumericILP.knapsackTruth p)
  change Models p≤2^p.n at cap
  rw [models,← OrdinalBits.width_le_iff,width] at cap
  apply below_of_one_bits _ _ _ rfl rfl rfl (goal_one b)
  change 4+b≤p.n
  omega

/-- Include all integer factors greater than one in the strict class. -/
theorem strict_minimum (b f : Nat) (p : KnapsackInstance) (tagged : 1<f)
    (models : Models p=amount b*f) : Below (RankKnapsack.freeItem (emit b)) p := by
  have cap := CountCubes.count_le (NumericILP.knapsackTruth p)
  change Models p≤2^p.n at cap
  rw [models,Nat.mul_comm] at cap
  have n := OrdinalBits.strict_width (positive b) tagged cap
  rw [width] at n
  apply below_of_one_bits (RankKnapsack.freeItem (emit b)) _ _ rfl rfl rfl (goal_one b)
  change 4+b+1≤p.n
  omega

theorem decision_minimum (p : KnapsackInstance) : Below (RankKnapsack.emit 1) p :=
  below_of_one_bits _ _ (Nat.zero_le p.n) rfl rfl rfl rfl

end NPFormal.RankedFifteenKnapsack
