import KnapsackOneBit
import RankKnapsackFactor
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192
set_option maxHeartbeats 0

namespace NPFormal.WalkKnapsackPayload
open KnapsackOneBit (Profile modelCount)
open NumericILP (KnapsackInstance knapsackTruth knapsackProblem)
open RankKnapsackFactor (payload payload_lower)

def Models (p : KnapsackInstance) : Nat := CountCubes.count (knapsackTruth p)

def Census (n : Nat) (allowed : Nat → Bool) : Prop :=
  ∀ x y z : Fin (n+1), x.val+y.val+z.val≤n →
    ∀ c g : Bool, allowed (modelCount ⟨x.val,y.val,z.val,n-(x.val+y.val+z.val)⟩ c g)=true

theorem census_complete {n : Nat} {allowed : Nat → Bool} (checked : Census n allowed)
    (s : Profile) (shape : s.total=n) (c g : Bool) : allowed (modelCount s c g)=true := by
  have sum : s.free+s.profitOnly+s.weightOnly+s.both=n := shape
  have room : s.free+s.profitOnly+s.weightOnly≤n := by omega
  have h := checked ⟨s.free,by omega⟩ ⟨s.profitOnly,by omega⟩ ⟨s.weightOnly,by omega⟩ room c g
  have finish : n-(s.free+s.profitOnly+s.weightOnly)=s.both := by omega
  change allowed (modelCount ⟨s.free,s.profitOnly,s.weightOnly,_⟩ c g)=true at h
  rw [finish] at h
  exact h

theorem exactCensus : Census 12 (fun k => k != 2520) := by
  unfold Census
  decide +kernel

theorem strictCensus : Census 13 (fun k => (k != 5040) && (k != 7560)) := by
  unfold Census
  decide +kernel

def OneBit (p : KnapsackInstance) : Prop :=
  p.weightBits=1 ∧ p.profitBits=1 ∧ p.capacityBits=1 ∧ p.goalBits=1

theorem oneBit_floor (p : KnapsackInstance) (small : payload p≤2*p.n+2) (positive : 0<p.n) :
    OneBit p := by
  have wp := p.weightBitsPositive
  have pp := p.profitBitsPositive
  have cp := p.capacityBitsPositive
  have gp := p.goalBitsPositive
  have sum : p.weightBits+p.profitBits≤2 := by
    apply Nat.le_of_not_gt
    intro excess
    have items := Nat.mul_le_mul_left p.n (show 3≤p.weightBits+p.profitBits by omega)
    simp only [payload] at small
    omega
  have base : p.n*(p.weightBits+p.profitBits)=p.n*2 :=
    congrArg (p.n * ·) (show p.weightBits+p.profitBits=2 by omega)
  unfold payload at small
  rw [base] at small
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem exact_items (p : KnapsackInstance) (models : Models p=2520) : 12≤p.n := by
  have bound := CountCubes.count_le (knapsackTruth p)
  change Models p≤2^p.n at bound
  rw [models] at bound
  exact (OrdinalBits.width_le_iff 2520 p.n).mpr bound

theorem strict_items (p : KnapsackInstance) (factor : Nat) (strict : 1<factor)
    (models : Models p=factor*2520) : 13≤p.n := by
  have bound := CountCubes.count_le (knapsackTruth p)
  change Models p≤2^p.n at bound
  rw [models] at bound
  exact OrdinalBits.strict_width (count:=2520) (by decide) strict bound

theorem exact_oneBit_items (p : KnapsackInstance) (models : Models p=2520) (bits : OneBit p) :
    13≤p.n := by
  have items := exact_items p models
  apply Nat.le_of_not_gt
  intro small
  have n : p.n=12 := by omega
  obtain ⟨bw,bp,bc,bg⟩ := bits
  obtain ⟨s,c,g,hs,e⟩ := KnapsackOneBit.of_instance p bw bp bc bg
  change Models p=modelCount s c g at e
  have excluded := census_complete exactCensus s (hs.trans n) c g
  rw [← e,models] at excluded
  simp at excluded

theorem strict_oneBit_items (p : KnapsackInstance) (factor : Nat) (strict : 1<factor)
    (models : Models p=factor*2520) (bits : OneBit p) : 14≤p.n := by
  have items := strict_items p factor strict models
  apply Nat.le_of_not_gt
  intro small
  have n : p.n=13 := by omega
  have bound := CountCubes.count_le (knapsackTruth p)
  change Models p≤2^p.n at bound
  rw [models,n] at bound
  have factors : factor=2 ∨ factor=3 := by omega
  obtain ⟨bw,bp,bc,bg⟩ := bits
  obtain ⟨s,c,g,hs,e⟩ := KnapsackOneBit.of_instance p bw bp bc bg
  change Models p=modelCount s c g at e
  have excluded := census_complete strictCensus s (hs.trans n) c g
  rw [← e,models] at excluded
  rcases factors with rfl | rfl <;> simp at excluded

/-- Every exact Knapsack tape with this many satisfying masks costs 27 bits or more. -/
theorem exact_minimum (p : KnapsackInstance) (models : Models p=2520) : 27≤payload p := by
  have floor := payload_lower p
  have items := exact_items p models
  apply Nat.le_of_not_gt
  intro small
  have bits := oneBit_floor p (by omega) (by omega)
  have more := exact_oneBit_items p models bits
  omega

/-- Every positive integer strict divisor is included, with no restriction on
    the representation of the accepted subsets or on the target's size. -/
theorem strict_minimum (p : KnapsackInstance) (factor : Nat) (strict : 1<factor)
    (models : Models p=factor*2520) : 29≤payload p := by
  have floor := payload_lower p
  have items := strict_items p factor strict models
  apply Nat.le_of_not_gt
  intro small
  have bits := oneBit_floor p (by omega) (by omega)
  have more := strict_oneBit_items p factor strict models bits
  omega

theorem models_of_equiv (p : KnapsackInstance) (q : Nat)
    (code : WitnessEquiv (Fin q) (Solutions knapsackProblem p)) : Models p=q := by
  simpa only [Models,finEnumeration,List.length_finRange] using
    PartitionCore.count_of_equiv (knapsackTruth p) code (finEnumeration q)

end NPFormal.WalkKnapsackPayload
