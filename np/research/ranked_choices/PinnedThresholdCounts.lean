import BitThresholdRank
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PinnedThresholdCounts
open BitThresholdRank (tail)
open VertexSubsets (card)
open CountCubes

def pins {n : Nat} (p : Fin n → Bool) : Fin n → Option Bool :=
  fun i => if p i then some true else none

def accepted {n : Nat} (p : Fin n → Bool) (k : Nat) (w : Fin n → Bool) : Bool :=
  agrees (pins p) w && decide (k≤card w)

theorem card_last {n : Nat} (bit : Bool) (w : Fin n → Bool) :
    card (Fin.lastCases bit w)=card w+bit.toNat := by
  unfold card FiniteRegions.card
  rw [List.finRange_succ_last]
  cases bit <;> simp [List.filter_append,List.filter_map,Function.comp_def]

theorem card_capped {n : Nat} (p : Fin n → Bool) : card p≤n := by
  simpa [card,FiniteRegions.card] using List.length_filter_le p (List.finRange n)

theorem branch_false {n : Nat} (p : Fin (n+1) → Bool) (k : Nat) (w : Fin n → Bool) :
    accepted p k (Fin.lastCases false w)=
      if p (Fin.last n) then false else accepted (fun i => p i.castSucc) k w := by
  unfold accepted
  rw [agrees_split,card_last]
  cases h : p (Fin.last n) <;> simp [pins,h,matchBit] <;> rfl

theorem branch_true {n : Nat} (p : Fin (n+1) → Bool) (k : Nat) (w : Fin n → Bool) :
    accepted p k (Fin.lastCases true w)=accepted (fun i => p i.castSucc) (k-1) w := by
  unfold accepted
  rw [agrees_split,card_last]
  have same : decide (k≤card w+1)=decide (k-1≤card w) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  cases h : p (Fin.last n) <;> simp [pins,h,matchBit,same] <;> rfl

theorem pinned_count {n : Nat} (p : Fin n → Bool) (k : Nat) :
    count (accepted p k)=tail (n-card p) (k-card p) := by
  induction n generalizing k with
  | zero =>
    have eq : accepted p k=(fun _ => decide (k=0)) := by
      funext w
      simp [accepted,agrees,BitThresholdRank.card_empty]
    rw [eq,BitThresholdRank.card_empty,Nat.sub_zero,Nat.sub_zero]
    by_cases zero : k=0
    · simp [zero,count,CanonicalColumns.columns,tail]
    · simp [zero,count,CanonicalColumns.columns,tail]
  | succ n ih =>
    let tailPins := fun i : Fin n => p i.castSucc
    have cap := card_capped tailPins
    have eq : Fin.lastCases (p (Fin.last n)) tailPins=p := by
      funext i
      exact Fin.lastCases (by simp) (fun _ => by simp [tailPins]) i
    have counted := card_last (p (Fin.last n)) tailPins
    rw [eq] at counted
    rw [count_split]
    by_cases h : p (Fin.last n)=true
    · have off : (fun w => accepted p k (Fin.lastCases false w))=(fun _ : Fin n → Bool => false) := by
        funext w
        simp [branch_false,h]
      rw [h] at counted
      change card p=card tailPins+1 at counted
      rw [off,count_false,Nat.zero_add,show (fun w => accepted p k (Fin.lastCases true w))=
        accepted tailPins (k-1) from funext (branch_true p k),ih, counted]
      rw [show n+1-(card tailPins+1)=n-card tailPins by omega,
        show k-1-card tailPins=k-(card tailPins+1) by omega]
    · have off : (fun w => accepted p k (Fin.lastCases false w))=accepted tailPins k := by
        funext w
        simp [branch_false,h,tailPins]
      have no : p (Fin.last n)=false := Bool.eq_false_iff.mpr h
      rw [no] at counted
      change card p=card tailPins+0 at counted
      rw [off,show (fun w => accepted p k (Fin.lastCases true w))=
        accepted tailPins (k-1) from funext (branch_true p k),ih,ih,counted]
      simp only [Nat.add_zero]
      rw [show n+1-card tailPins=(n-card tailPins)+1 by omega]
      rw [tail,show k-1-card tailPins=k-card tailPins-1 by omega]

end NPFormal.PinnedThresholdCounts
