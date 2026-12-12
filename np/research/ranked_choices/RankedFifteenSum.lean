import SubsetDensity
import RankedFifteenFrontier
import KnapsackDisjoint
import NPFormal.Numeric.SmallOnes
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

namespace NPFormal.RankedFifteenSum
open RankedFifteenBounds (amount positive)
open SubsetDensity (models)
open PartitionCore (weight)
open NumericILP (SumInstance sumProblem sumTruth)
open SumFields (payload)

def Models (p : SumInstance) : Nat := models p.items p.target

def active (oneBit : Bool) : Nat := if oneBit then 15 else 6
def target (oneBit : Bool) : Nat := if oneBit then 1 else 2
def field (oneBit : Bool) : Nat := if oneBit then 1 else 2

def emit (oneBit : Bool) (b : Nat) : SumInstance where
  n := active oneBit+b
  items := Fin.addCases (fun _ => 1) (fun _ => 0)
  target := target oneBit
  itemBits := 1
  targetBits := field oneBit
  itemBitsPositive := by decide
  targetBitsPositive := by cases oneBit <;> decide
  itemsFit i := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;>
      simp [Fin.addCases_left,Fin.addCases_right]
  targetFits := by cases oneBit <;> decide

def pred (oneBit : Bool) (w : Fin (active oneBit) → Bool) : Bool :=
  decide (weight (fun _ => 1) w=target oneBit)

theorem active_count (oneBit : Bool) : CountCubes.count (pred oneBit)=15 := by
  change CountCubes.count (fun w : Fin (active oneBit) → Bool =>
    decide (weight (fun _ => 1) w=target oneBit))=15
  rw [SmallOnes.count_binomial]
  cases oneBit <;> decide +kernel

theorem active_length (oneBit : Bool) :
    (KnapsackDisjoint.keptMasks (active oneBit) (pred oneBit)).values.length=15 := by
  have size := PartitionCore.count_of_equiv (pred oneBit)
    (KnapsackDisjoint.maskCode (active oneBit) (pred oneBit))
    (finEnumeration _)
  rw [active_count] at size
  simpa only [finEnumeration,List.length_finRange] using size.symm

def split (oneBit : Bool) (b : Nat) :
    WitnessEquiv (Solutions sumProblem (emit oneBit b))
      ({w // pred oneBit w=true} × (Fin b → Bool)) :=
  ((KnapsackDisjoint.wordSplit (active oneBit) b).restrict _ _
    (fun w => by
      change decide (weight (Fin.addCases (fun _ : Fin (active oneBit) => 1)
        (fun _ : Fin b => 0)) w=target oneBit)=true ↔
          pred oneBit (fun i => w (i.castAdd b))=true
      rw [KnapsackDisjoint.weight_parts,KnapsackDisjoint.no_weight,Nat.add_zero]
      rfl)).trans (SupportCompression.peel _)

def rank (oneBit : Bool) (b : Nat) :
    WitnessEquiv (Fin (amount b)) (Solutions sumProblem (emit oneBit b)) :=
  (WitnessEquiv.finProduct 15 (2^b) (Nat.two_pow_pos _)).symm.trans
    ((((WitnessEquiv.finCast (active_length oneBit).symm).trans
      (KnapsackDisjoint.maskCode (active oneBit) (pred oneBit))).product
        (BitCodes.equivalence b).symm).trans (split oneBit b).symm)

theorem exact_count (oneBit : Bool) (b : Nat) : Models (emit oneBit b)=amount b := by
  change CountCubes.count (sumTruth (emit oneBit b))=amount b
  simpa only [finEnumeration,List.length_finRange] using
    PartitionCore.count_of_equiv (sumTruth (emit oneBit b)) (rank oneBit b) (finEnumeration _)

theorem strict_count (oneBit : Bool) (b : Nat) : Models (emit oneBit (b+1))=amount b*2 := by
  rw [exact_count,RankedFifteenFrontier.next_amount]

def exact {P : Problem} (oneBit : Bool) (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P sumProblem :=
  ⟨fun p => emit oneBit (b p),fun p => (source p).trans (rank oneBit (b p))⟩

def strict {P : Problem} (oneBit : Bool) (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P sumProblem where
  map p := emit oneBit (b p+1)
  factor _ := 2
  positive _ := by decide
  witnesses p := ((((source p).product (WitnessEquiv.refl (Fin 2))).trans
    (WitnessEquiv.finProduct (amount (b p)) 2 (by decide))).trans
    ((WitnessEquiv.finCast (RankedFifteenFrontier.next_amount (b p)).symm).trans
      (rank oneBit (b p+1)))).symm

def vector (p : SumInstance) : List Nat := [p.n,p.itemBits,p.targetBits,payload p]

theorem exact_vector (oneBit : Bool) (b : Nat) : vector (emit oneBit b)=
    if oneBit then [b+15,1,1,b+16] else [b+6,1,2,b+8] := by
  cases oneBit <;>
    simp [vector,payload,emit,active,field,Nat.add_comm,Nat.add_left_comm]

theorem strict_vector (oneBit : Bool) (b : Nat) : vector (emit oneBit (b+1))=
    if oneBit then [b+16,1,1,b+17] else [b+7,1,2,b+9] := by
  cases oneBit <;> rw [exact_vector] <;> rfl

def Below (p q : SumInstance) : Prop :=
  p.n≤q.n ∧ p.itemBits≤q.itemBits ∧ p.targetBits≤q.targetBits ∧ payload p≤payload q

theorem item_bound (p : SumInstance) (b f : Nat) (tagged : Bool) (enough : 1+tagged.toNat≤f)
    (same : Models p=amount b*f) : b+6+tagged.toNat≤p.n := by
  have live : 0<Models p := by rw [same]; exact Nat.mul_pos (positive b) (by omega)
  have dvd : 15∣Models p := ⟨2^b*f,by simp only [same,amount,Nat.mul_assoc]⟩
  have bound : Models p≤3*2^(p.n-3) := SubsetDensity.density _ _ live dvd
  apply Nat.le_of_not_gt
  intro small
  have few := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat))
    (show p.n-3≤b+2+tagged.toNat by omega)
  have atLeast := Nat.mul_le_mul_left (amount b) enough
  rw [← same] at atLeast
  cases tagged
  · rw [show 1+false.toNat=1 by decide,Nat.mul_one,amount] at atLeast
    change 2^(p.n-3)≤2^(b+2) at few
    rw [Nat.pow_add] at few
    omega
  · change (15*2^b)*2≤Models p at atLeast
    change 2^(p.n-3)≤2^(b+3) at few
    rw [Nat.pow_add] at few
    omega

theorem power_linear (d : Nat) : d+1≤2^d := by
  induction d with
  | zero => decide
  | succ d ih => rw [Nat.pow_succ]; omega

theorem one_bit_bound (p : SumInstance) (b f : Nat) (tagged : Bool) (enough : 1+tagged.toNat≤f)
    (same : Models p=amount b*f) (bits : p.targetBits=1) : b+15+tagged.toNat≤p.n := by
  obtain ⟨m,z,u,size,pos,factor⟩ := SubsetDensity.strip_zeros p.items
  have countEq := factor p.target
  change Models p=models u p.target*2^z at countEq
  rw [same] at countEq
  have unit := (by simpa only [bits] using p.targetFits : p.target<2^1)
  have div : 15∣models u p.target := by
    apply ((by decide : Nat.Coprime 15 2).pow_right z).dvd_of_dvd_mul_right
    rw [← countEq,amount,Nat.mul_assoc]
    exact ⟨2^b*f,rfl⟩
  have live : 0<models u p.target := Nat.pos_of_ne_zero (fun h => by
    have big := Nat.mul_pos (positive b) (show 0<f by omega)
    rw [h,Nat.zero_mul] at countEq
    omega)
  have many := Nat.le_of_dvd live div
  have tOne : p.target=1 := by
    by_cases zero : p.target=0
    · rw [zero] at many
      have few : models u 0≤1 := LowTargetCounts.count_zero u pos
      omega
    · omega
  have room : models u p.target≤m := by
    rw [tOne]
    exact LowTargetCounts.count_one u pos
  by_cases long : b<z
  · have bit : tagged.toNat≤1 := by cases tagged <;> decide
    omega
  · let d := b-z
    have eq : d+z=b := by dsimp [d]; omega
    have bound := Nat.mul_le_mul_left (amount b) enough
    rw [countEq] at bound
    have low : (15*(1+tagged.toNat)*2^d)*2^z≤models u p.target*2^z := by
      calc
        _ = amount b*(1+tagged.toNat) := by
          rw [amount,← eq,Nat.pow_add]
          simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]
        _ ≤ _ := bound
    have need := Nat.le_of_mul_le_mul_right low (Nat.two_pow_pos z)
    have grow := power_linear d
    cases tagged
    · change 15*2^d≤models u p.target at need
      change b+15≤p.n
      omega
    · change 30*2^d≤models u p.target at need
      change b+16≤p.n
      omega

theorem coverage (p : SumInstance) (b f : Nat) (tagged : Bool) (enough : 1+tagged.toNat≤f)
    (same : Models p=amount b*f) : ∃ oneBit, Below (emit oneBit (b+tagged.toNat)) p := by
  have item := p.itemBitsPositive
  have targetBits := p.targetBitsPositive
  have floor := Nat.mul_le_mul_left p.n item
  simp only [Nat.mul_one] at floor
  by_cases one : p.targetBits=1
  · have n := one_bit_bound p b f tagged enough same one
    refine ⟨true,?_,item,show 1≤p.targetBits by omega,?_⟩
    · change 15+(b+tagged.toNat)≤p.n
      omega
    · change (15+(b+tagged.toNat))*1+1≤p.n*p.itemBits+p.targetBits
      omega
  · have n := item_bound p b f tagged enough same
    refine ⟨false,?_,item,show 2≤p.targetBits by omega,?_⟩
    · change 6+(b+tagged.toNat)≤p.n
      omega
    · change (6+(b+tagged.toNat))*1+2≤p.n*p.itemBits+p.targetBits
      omega

theorem exact_frontier (p : SumInstance) (b : Nat) (same : Models p=amount b) :
    ∃ oneBit, Below (emit oneBit b) p := by
  have h := coverage p b 1 false (by decide) (by simpa using same)
  exact h

theorem strict_frontier (p : SumInstance) (b f : Nat) (tagged : 1<f)
    (same : Models p=amount b*f) : ∃ oneBit, Below (emit oneBit (b+1)) p :=
  coverage p b f true tagged same

theorem incomparable (b : Nat) : ¬Below (emit false b) (emit true b) ∧
    ¬Below (emit true b) (emit false b) := by
  constructor
  · intro h
    have bad : 2≤1 := h.2.2.1
    omega
  · intro h
    have bad : 15+b≤6+b := h.1
    omega

def trueInstance : SumInstance := SumFields.pack Fin.elim0 0

def decision {P : Problem} (b : P.Instance → Nat)
    (source : ∀ p : P.Instance,WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    DecisionReduction P sumProblem :=
  ⟨fun _ => trueInstance,fun p => ⟨fun _ => ⟨⟨Fin.elim0,by
    change sumTruth trueInstance Fin.elim0=true
    decide⟩⟩,
    fun _ => ⟨(source p).decode ⟨0,positive (b p)⟩⟩⟩⟩

theorem decision_vector : vector trueInstance=[0,1,1,1] := by decide +kernel

theorem decision_minimum (p : SumInstance) : Below trueInstance p := by
  have ib := p.itemBitsPositive
  have tb := p.targetBitsPositive
  refine ⟨Nat.zero_le _,ib,tb,?_⟩
  change 1≤p.n*p.itemBits+p.targetBits
  omega

end NPFormal.RankedFifteenSum
