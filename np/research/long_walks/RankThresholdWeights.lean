import NPFormal.Numeric.AnchorCore
import NPFormal.BitCodes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankThresholdWeights
open PartitionCore (weight mass)

structure Plan (n : Nat) where
  weights : Fin n → Nat
  capacity : Nat

def slack {n : Nat} (p : Plan n) : Nat := mass p.weights-p.capacity

theorem selected_last {n : Nat} (a : Fin (n+1) → Nat) (w : Fin (n+1) → Bool) :
    weight a w=weight (fun i : Fin n => a i.castSucc) (fun i => w i.castSucc) +
      (if w (Fin.last n) then a (Fin.last n) else 0) := by
  simp [weight,LinearPairs.naturalValue,List.finRange_succ_last,List.map_append,List.map_map,Function.comp_def]

theorem mass_last {n : Nat} (a : Fin (n+1) → Nat) :
    mass a=mass (fun i : Fin n => a i.castSucc)+a (Fin.last n) := by
  simp [mass,List.finRange_succ_last,List.map_append,List.map_map,Function.comp_def]

theorem mass_order {n : Nat} (a b : Fin n → Nat) (each : ∀ i,a i≤b i) : mass a≤mass b := by
  have compare (ls : List (Fin n)) : (ls.map a).sum≤(ls.map b).sum := by
    induction ls with
    | nil => exact Nat.le_refl _
    | cons h t ih => exact Nat.add_le_add (each h) ih
  exact compare _

theorem selected_none {n : Nat} (a : Fin n → Nat) : weight a (fun _ => false)=0 := by
  simp [weight,LinearPairs.naturalValue,List.map_const',List.sum_replicate_nat]

theorem encode_none (n : Nat) : BitCodes.encode n (fun _ => false)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [BitCodes.encode,ih]

def low {n : Nat} (p : Plan (n+1)) (c : Nat) : Plan n :=
  ⟨fun i => p.weights i.castSucc,c⟩

def withHigh {n : Nat} (p : Plan n) (last cap : Nat) : Plan (n+1) :=
  ⟨fun i => if h : i.val<n then p.weights ⟨i.val,h⟩ else last,cap⟩

theorem withHigh_castSucc {n : Nat} (p : Plan n) (last cap : Nat) (i : Fin n) :
    (withHigh p last cap).weights i.castSucc=p.weights i := by
  simp [withHigh,Fin.val_castSucc,i.isLt]

theorem withHigh_last {n : Nat} (p : Plan n) (last cap : Nat) :
    (withHigh p last cap).weights (Fin.last n)=last := by
  simp [withHigh]

theorem withHigh_capacity {n : Nat} (p : Plan n) (last cap : Nat) :
    (withHigh p last cap).capacity=cap := rfl

theorem withHigh_mass {n : Nat} (p : Plan n) (last cap : Nat) :
    mass (withHigh p last cap).weights=mass p.weights+last := by
  rw [mass_last]
  simp only [withHigh_castSucc,withHigh_last]

/-- Minimal nonnegative weights for the fixed little-endian decoder.
    A zero cutoff bit forces that bit off. A one cutoff bit admits the
    entire lower cube when off and uses the child cutoff when on. -/
def compile : (n : Nat) → Nat → Plan n
  | 0,_ => ⟨fun _ => 0,0⟩
  | n+1,b =>
    if b<2^n then
      let p := compile n b
      withHigh p (p.capacity+1) p.capacity
    else
      let p := compile n (b-2^n)
      withHigh p (slack p) (mass p.weights)

theorem cap_fits_mass (n b : Nat) : (compile n b).capacity≤mass (compile n b).weights := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n =>
    unfold compile
    split
    · rw [mass_last]
      simp only [withHigh_castSucc,withHigh_last]
      change (compile n b).capacity≤mass (compile n b).weights+((compile n b).capacity+1)
      omega
    · rw [mass_last]
      simp only [withHigh_castSucc,withHigh_last]
      exact Nat.le_add_right _ _

theorem semantics (n b : Nat) (fit : b<2^n) (word : Fin n → Bool) :
    weight (compile n b).weights word≤(compile n b).capacity ↔ BitCodes.encode n word≤b := by
  induction n generalizing b with
  | zero => simp [compile,weight,LinearPairs.naturalValue,BitCodes.encode]
  | succ n ih =>
    let tail : Fin n → Bool := fun i => word i.castSucc
    have space := BitCodes.encode_lt n tail
    have pow : 2^(n+1)=2^n*2 := Nat.pow_succ _ _
    by_cases small : b<2^n
    · have h := ih b small tail
      rw [compile,ite_eq_left small,selected_last]
      simp only [withHigh_castSucc,withHigh_last,withHigh_capacity]
      cases high : word (Fin.last n)
      · simpa only [BitCodes.encode,high,Bool.false_eq_true,ite_false,Nat.add_zero,tail] using h
      · simp only [BitCodes.encode,high,ite_true]
        change _ ↔ BitCodes.encode n tail+2^n≤b
        omega
    · let c := compile n (b-2^n)
      have h := ih (b-2^n) (by omega) tail
      have limit := AnchorCore.selected_bound c.weights tail
      have fits := cap_fits_mass n (b-2^n)
      change c.capacity≤mass c.weights at fits
      rw [compile,ite_eq_right small,selected_last]
      simp only [withHigh_castSucc,withHigh_last,withHigh_capacity]
      cases high : word (Fin.last n)
      · simp only [BitCodes.encode,high,Bool.false_eq_true,ite_false,Nat.add_zero]
        change weight c.weights tail≤mass c.weights ↔ BitCodes.encode n tail≤b
        exact ⟨fun _ => by omega,fun _ => limit⟩
      · simp only [BitCodes.encode,high,ite_true]
        change weight c.weights tail+(mass c.weights-c.capacity)≤mass c.weights ↔
          BitCodes.encode n tail+2^n≤b
        change (weight c.weights tail≤c.capacity ↔ BitCodes.encode n tail≤b-2^n) at h
        omega

def Agrees {n : Nat} (p : Plan n) (b : Nat) : Prop :=
  ∀ word,weight p.weights word≤p.capacity ↔ BitCodes.encode n word≤b

theorem slice {n : Nat} (p : Plan (n+1)) (b : Nat) (correct : Agrees p b)
    (head : Bool) (fit : (if head then p.weights (Fin.last n) else 0)≤p.capacity)
    (bound : (if head then 2^n else 0)≤b) :
    Agrees (low p (p.capacity-(if head then p.weights (Fin.last n) else 0)))
      (b-(if head then 2^n else 0)) := by
  intro word
  have h := correct (Fin.lastCases head word)
  rw [selected_last,BitCodes.encode] at h
  simp only [Fin.lastCases_last,Fin.lastCases_castSucc] at h
  change weight (fun i : Fin n => p.weights i.castSucc) word≤
    p.capacity-(if head then p.weights (Fin.last n) else 0) ↔
      BitCodes.encode n word≤b-(if head then 2^n else 0)
  cases head
  · simpa only [Bool.false_eq_true,ite_false,Nat.add_zero,Nat.sub_zero] using h
  · simp only [ite_true] at fit bound h ⊢
    change (weight (fun i : Fin n => p.weights i.castSucc) word+p.weights (Fin.last n)≤p.capacity
      ↔ BitCodes.encode n word+2^n≤b) at h
    omega

theorem minimal (n b : Nat) (fit : b<2^n) (target : Plan n) (correct : Agrees target b) :
    let p := compile n b
    (∀ i,p.weights i≤target.weights i) ∧ p.capacity≤target.capacity ∧ slack p≤slack target := by
  induction n generalizing b with
  | zero =>
    exact ⟨fun i => Fin.elim0 i,Nat.zero_le _,Nat.zero_le _⟩
  | succ n ih =>
    let h := target.weights (Fin.last n)
    let lower := fun i : Fin n => target.weights i.castSucc
    have total : mass target.weights=mass lower+h := mass_last target.weights
    have pow : 2^(n+1)=2^n*2 := Nat.pow_succ _ _
    have onNone := correct (Fin.lastCases true (fun _ => false))
    have offAll := correct (Fin.lastCases false (fun _ => true))
    rw [selected_last,BitCodes.encode] at onNone offAll
    simp only [Fin.lastCases_last,Fin.lastCases_castSucc,ite_true,ite_false,Bool.false_eq_true,
      selected_none,encode_none,Nat.zero_add,Nat.add_zero,AnchorCore.all_selected,lower] at onNone offAll
    change (h≤target.capacity ↔ 2^n≤b) at onNone
    change (mass lower≤target.capacity ↔ _) at offAll
    by_cases small : b<2^n
    · let c := compile n b
      have lowOK : Agrees (low target target.capacity) b := by
        simpa only [Bool.false_eq_true,ite_false,Nat.sub_zero] using
          slice target b correct false (by simp) (by simp)
      have ⟨each,cap,_⟩ := ih b small (low target target.capacity) lowOK
      change ∀ i,c.weights i≤lower i at each
      change c.capacity≤target.capacity at cap
      have none : target.capacity<h := by omega
      have oldMass := mass_order c.weights lower each
      change _ ∧ _ ∧ _
      rw [compile,ite_eq_left small]
      change (∀ i,(withHigh c (c.capacity+1) c.capacity).weights i≤target.weights i) ∧
        c.capacity≤target.capacity ∧ slack (withHigh c (c.capacity+1) c.capacity)≤slack target
      refine ⟨?_,cap,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have bound : c.capacity+1≤h := by omega
          simpa only [withHigh_last,h] using bound
        · simpa only [withHigh_castSucc,lower] using each j
      · change mass (withHigh c (c.capacity+1) c.capacity).weights-c.capacity≤
          mass target.weights-target.capacity
        rw [withHigh_mass,total]
        omega
    · let c := compile n (b-2^n)
      have highFits : h≤target.capacity := onNone.mpr (by omega)
      have capAll : mass lower≤target.capacity := offAll.mpr
        (Nat.le_trans (Nat.le_of_lt (BitCodes.encode_lt n _)) (by omega))
      have lowOK : Agrees (low target (target.capacity-h)) (b-2^n) :=
        slice target b correct true highFits (show 2^n≤b by omega)
      have ⟨each,_,gap⟩ := ih (b-2^n) (by omega) (low target (target.capacity-h)) lowOK
      change ∀ i,c.weights i≤lower i at each
      change slack c≤mass lower-(target.capacity-h) at gap
      have oldMass := mass_order c.weights lower each
      change _ ∧ _ ∧ _
      rw [compile,ite_eq_right small]
      change (∀ i,(withHigh c (slack c) (mass c.weights)).weights i≤target.weights i) ∧
        mass c.weights≤target.capacity ∧ slack (withHigh c (slack c) (mass c.weights))≤slack target
      refine ⟨?_,Nat.le_trans oldMass capAll,?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · have bound : slack c≤h := by omega
          simpa only [withHigh_last,h] using bound
        · simpa only [withHigh_castSucc,lower] using each j
      · change mass (withHigh c (slack c) (mass c.weights)).weights-mass c.weights≤
          mass target.weights-target.capacity
        rw [withHigh_mass,total]
        omega

def cached : (n : Nat) → Nat → Plan n × Nat
  | 0,b => (compile 0 b,0)
  | n+1,b =>
    if b<2^n then
      let (p,total) := cached n b
      let added := p.capacity+1
      (withHigh p added p.capacity,total+added)
    else
      let (p,total) := cached n (b-2^n)
      let added := total-p.capacity
      (withHigh p added total,total+added)

/-- Store the running mass, so interpreting the compiler never recalculates
    the lower weight vector when emitting another coordinate. -/
theorem cached_eq (n b : Nat) :
    cached n b=(compile n b,mass (compile n b).weights) := by
  induction n generalizing b with
  | zero => rfl
  | succ n ih =>
    by_cases small : b<2^n
    · simp only [cached,compile,ite_eq_left small,ih b,withHigh_mass]
    · simp only [cached,compile,ite_eq_right small,ih (b-2^n),slack,withHigh_mass]

end NPFormal.RankThresholdWeights
