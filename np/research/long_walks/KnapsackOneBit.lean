import RankThresholdWeights
import NPFormal.NumericILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.KnapsackOneBit
open CountCubes (count)
open PartitionCore (weight)

structure Profile where
  free : Nat
  profitOnly : Nat
  weightOnly : Nat
  both : Nat

def Profile.total (p : Profile) : Nat := p.free+p.profitOnly+p.weightOnly+p.both

def Profile.push (p : Profile) (weight profit : Bool) : Profile :=
  match weight,profit with
  | false,false => {p with free := p.free+1}
  | false,true => {p with profitOnly := p.profitOnly+1}
  | true,false => {p with weightOnly := p.weightOnly+1}
  | true,true => {p with both := p.both+1}

def profile : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Profile
  | 0,_,_ => ⟨0,0,0,0⟩
  | n+1,a,b => (profile n (fun i => a i.castSucc) (fun i => b i.castSucc)).push (a (Fin.last n)) (b (Fin.last n))

theorem profile_total (n : Nat) (a b : Fin n → Bool) : (profile n a b).total=n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have total := ih (fun i => a i.castSucc) (fun i => b i.castSucc)
    cases aw : a (Fin.last n) <;> cases bw : b (Fin.last n) <;>
      simp [profile,Profile.push,Profile.total,aw,bw] at * <;> omega

def capacityModels (p : Profile) (capacity silent : Bool) : Nat :=
  let free := if silent then p.free else p.free+p.profitOnly
  let ones := if silent then p.weightOnly else p.weightOnly+p.both
  2^free * (if capacity then ones+1 else 1)

def modelCount (p : Profile) (capacity goal : Bool) : Nat :=
  capacityModels p capacity false -
    (if goal then capacityModels p capacity true else 0)

def restrictTruth {n : Nat} (a b : Fin n → Bool) (capacity silent : Bool)
    (w : Fin n → Bool) : Bool :=
  decide (weight (fun i => (a i).toNat) w≤capacity.toNat) &&
    (!silent || decide (weight (fun i => (b i).toNat) w=0))

theorem low {n : Nat} (a b : Fin (n+1) → Bool) (capacity silent : Bool) (w : Fin n → Bool) :
    restrictTruth a b capacity silent (Fin.lastCases false w)=
      restrictTruth (fun i => a i.castSucc) (fun i => b i.castSucc) capacity silent w := by
  simp [restrictTruth,RankThresholdWeights.selected_last]

theorem high {n : Nat} (a b : Fin (n+1) → Bool) (capacity silent : Bool) (w : Fin n → Bool) :
    restrictTruth a b capacity silent (Fin.lastCases true w)=
      if (a (Fin.last n) && !capacity) || (b (Fin.last n) && silent) then false
      else restrictTruth (fun i => a i.castSucc) (fun i => b i.castSucc)
        (capacity && !a (Fin.last n)) silent w := by
  have one (v : Nat) : 1+v≤1 ↔ v=0 := by omega
  have other (v : Nat) : v+1≤1 ↔ v=0 := by omega
  cases aw : a (Fin.last n) <;> cases bw : b (Fin.last n) <;> cases capacity <;> cases silent <;>
    simp [restrictTruth,RankThresholdWeights.selected_last,aw,bw,Nat.add_eq_zero_iff,one,other]

theorem capacity_count {n : Nat} (a b : Fin n → Bool) (capacity silent : Bool) :
    count (restrictTruth a b capacity silent)=capacityModels (profile n a b) capacity silent := by
  induction n generalizing capacity silent with
  | zero => cases capacity <;> cases silent <;>
      simp [count,restrictTruth,weight,LinearPairs.naturalValue,CanonicalColumns.columns,capacityModels,profile]
  | succ n ih =>
    rw [CountCubes.count_split]
    simp only [low,high]
    have powStep (x y : Nat) : 2^(x+1+y)=2^(x+y)*2 := by
      rw [show x+1+y=x+y+1 by omega,Nat.pow_succ]
    cases aw : a (Fin.last n) <;> cases bw : b (Fin.last n) <;> cases capacity <;> cases silent <;>
      simp [aw,bw,ih,profile,Profile.push,capacityModels,powStep,Nat.pow_succ, ← Nat.add_assoc,
        Nat.mul_add, Nat.add_mul, Nat.mul_two, Nat.two_mul] <;> omega

private theorem split_filter {A : Type} (ls : List A) (a b : A → Bool) :
    (ls.filter (fun u => a u && !b u)).length+(ls.filter (fun u => a u && b u)).length =
      (ls.filter a).length := by
  induction ls with
  | nil => rfl
  | cons h t ih => cases ha : a h <;> cases hb : b h <;> simp [ha,hb] <;> omega

def truth {n : Nat} (a b : Fin n → Bool) (capacity goal : Bool) (w : Fin n → Bool) : Bool :=
  decide (weight (fun i => (a i).toNat) w≤capacity.toNat ∧
    goal.toNat≤weight (fun i => (b i).toNat) w)

theorem truth_count {n : Nat} (a b : Fin n → Bool) (capacity goal : Bool) :
    count (truth a b capacity goal)=modelCount (profile n a b) capacity goal := by
  cases goal
  · have eq : truth a b capacity false=restrictTruth a b capacity false := by
      funext w
      simp [truth,restrictTruth]
    rw [eq,capacity_count]
    simp [modelCount]
  · let under := restrictTruth a b capacity false
    let zero := fun w => decide (weight (fun i => (b i).toNat) w=0)
    have kept : (fun w => under w && !zero w)=truth a b capacity true := by
      funext w
      apply Bool.eq_iff_iff.mpr
      simp [under,zero,truth,restrictTruth]
      omega
    have lost : (fun w => under w && zero w)=restrictTruth a b capacity true := by
      funext w
      simp [under,zero,restrictTruth]
    have eq := split_filter (CanonicalColumns.columns n).values under zero
    change count (fun w => under w && !zero w)+count (fun w => under w && zero w)=count under at eq
    rw [kept,lost] at eq
    change _ = count (restrictTruth a b capacity false) at eq
    rw [capacity_count,capacity_count] at eq
    simp [modelCount]
    omega

theorem of_instance (p : NumericILP.KnapsackInstance) (bw : p.weightBits=1) (bp : p.profitBits=1)
    (bc : p.capacityBits=1) (bg : p.goalBits=1) :
    ∃ (s : Profile) (c g : Bool), s.total=p.n ∧ count (NumericILP.knapsackTruth p)=modelCount s c g := by
  have binary (v : Nat) (fit : v<2^1) : (decide (v=1)).toNat=v := by
    by_cases one : v=1
    · simp [one]
    · have zero : v=0 := by omega
      simp [zero]
  let a := fun i => decide (p.weights i=1)
  let b := fun i => decide (p.profits i=1)
  let c := decide (p.capacity=1)
  let g := decide (p.goal=1)
  have aw : (fun i => (a i).toNat)=p.weights := by
    funext i
    exact binary _ (bw ▸ p.weightsFit i)
  have bp' : (fun i => (b i).toNat)=p.profits := by
    funext i
    exact binary _ (bp ▸ p.profitsFit i)
  have cp : c.toNat=p.capacity := binary _ (bc ▸ p.capacityFits)
  have gp : g.toNat=p.goal := binary _ (bg ▸ p.goalFits)
  have eq : truth a b c g=NumericILP.knapsackTruth p := by
    funext w
    simp only [truth,aw,bp',cp,gp,NumericILP.knapsackTruth,weight]
  exact ⟨profile p.n a b,c,g,profile_total _ _ _,eq ▸ truth_count _ _ _ _⟩

end NPFormal.KnapsackOneBit
