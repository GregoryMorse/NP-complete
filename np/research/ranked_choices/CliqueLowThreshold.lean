import CliqueSupport
import BitThresholdRank
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueLowThreshold
open SubsetDuality (Instance)
open SubsetCountBounds (models truth truth_iff)
open VertexSubsets (card clique)
open BitThresholdRank (tail tail_count)
open CountCubes (count)

theorem selected_pair {n : Nat} (w : Fin n → Bool) (a b : Fin n) (different : a≠b)
    (first : w a=true) (second : w b=true) : 2≤card w := by
  have distinct : [a,b].Nodup := by simp [different]
  have inside : [a,b] ⊆ (List.finRange n).filter w := by
    intro i member
    have chosen : w i=true := by
      simp [List.mem_cons] at member
      rcases member with rfl | rfl
      · exact first
      · exact second
    exact List.mem_filter.mpr ⟨List.mem_finRange _,chosen⟩
  exact distinct.length_le_of_subset inside

theorem small_clique (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool) (size : card w<2) :
    clique g w := by
  intro u v ne a b
  have many := selected_pair w u v ne a b
  omega

def high (p : Instance) : Instance := ⟨p.graph,max p.bound 2⟩

def smallMass (n : Nat) (k : Int) : Nat := if k≤1 then n+(if k≤0 then 1 else 0) else 0

def small {n : Nat} (k : Int) (w : Fin n → Bool) : Bool :=
  decide (k≤(card w : Int) ∧ card w<2)

theorem partition_count {n : Nat} (xs : List (Fin n → Bool))
    (guard : (Fin n → Bool) → Bool) (k : Int) :
    (xs.filter (fun w => decide (k≤(card w : Int)) && guard w)).length=
    (xs.filter (fun w => decide (max k 2≤(card w : Int)) && guard w)).length+
    (xs.filter (fun w => small k w && guard w)).length := by
  have highTest (w : Fin n → Bool) :
      (max k 2≤(card w : Int)) ↔ k≤(card w : Int) ∧ 2≤card w := by omega
  induction xs with
  | nil => rfl
  | cons w rest ih =>
    by_cases h : k≤(card w : Int) <;> by_cases large : 2≤card w <;> cases test : guard w <;>
      simp [highTest,small,h,large,show card w<2 ↔ ¬2≤card w by omega,test,ih] <;> omega

theorem low_gap_one (n : Nat) : tail n 1+1=tail n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tail n 1+tail n 0+1=tail n 0+tail n 0
    omega

theorem low_gap_two (n : Nat) : tail n 2+n=tail n 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change tail n 2+tail n 1+(n+1)=tail n 1+tail n 0
    have first := low_gap_one n
    omega

theorem count_small (n : Nat) (k : Int) : count (small (n:=n) k)=smallMass n k := by
  have partition := partition_count (CanonicalColumns.columns n).values (fun _ => true) k
  simp only [Bool.and_true] at partition
  have norm (bound : Int) : (fun w : Fin n → Bool => decide (bound≤(card w : Int)))=
      (fun w => decide (bound.toNat≤card w)) := by
    funext w
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,Int.toNat_le]
  change count (fun w : Fin n → Bool => decide (k≤(card w : Int)))=
    count (fun w => decide (max k 2≤(card w : Int)))+count (small k) at partition
  rw [norm k,norm (max k 2),tail_count,tail_count] at partition
  by_cases zero : k≤0
  · rw [show k.toNat=0 by omega,Int.max_eq_right (by omega : k≤2)] at partition
    have one := low_gap_one n
    have two := low_gap_two n
    change tail n 0=tail n 2+count (small k) at partition
    simp only [smallMass,ite_eq_left zero,ite_eq_left (show k≤1 by omega)]
    omega
  · by_cases one : k≤1
    · rw [show k.toNat=1 by omega,Int.max_eq_right (by omega : k≤2)] at partition
      have two := low_gap_two n
      change tail n 1=tail n 2+count (small k) at partition
      simp only [smallMass,ite_eq_left one,ite_eq_right zero,Nat.add_zero]
      omega
    · rw [Int.max_eq_left (by omega : 2≤k)] at partition
      simp only [smallMass,ite_eq_right one]
      omega

theorem count_decompose (p : Instance) :
    models .clique p=models .clique (high p)+smallMass p.graph.n p.bound := by
  let proper := fun w : Fin p.graph.n → Bool => @decide (clique p.graph w) (by unfold clique; infer_instance)
  have original (w : Fin p.graph.n → Bool) :
      (decide (p.bound≤(card w : Int)) && proper w)=truth .clique p w := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,truth_iff,decide_eq_true_eq,proper]
    rfl
  have lifted (w : Fin p.graph.n → Bool) :
      (decide (max p.bound 2≤(card w : Int)) && proper w)=truth .clique (high p) w := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq,proper]
    exact (truth_iff .clique (high p) w).symm
  have plain (w : Fin p.graph.n → Bool) : (small p.bound w && proper w)=small p.bound w := by
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,proper,decide_eq_true_eq]
    exact ⟨And.left,fun h => ⟨h,small_clique _ _ (of_decide_eq_true h).2⟩⟩
  have counts := partition_count (CanonicalColumns.columns p.graph.n).values proper p.bound
  rw [funext original,funext lifted,funext plain] at counts
  change models .clique p=models .clique (high p)+count (small p.bound) at counts
  rw [count_small] at counts
  exact counts

theorem core_formula (p : Instance) :
    models .clique p=models .clique (CliqueSupport.output (high p))+smallMass p.graph.n p.bound := by
  rw [count_decompose p,CliqueSupport.large_count (high p) (Int.le_max_right _ _)]

end NPFormal.CliqueLowThreshold
