import NPFormal.VertexSubsets
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.FiniteSelections
open VertexSubsets

theorem card_split (n : Nat) (w : Fin (n+1) → Bool) :
    card w=card (fun i : Fin n => w i.castSucc)+(if w (Fin.last n) then 1 else 0) := by
  cases value : w (Fin.last n) <;>
    simp [card,FiniteRegions.card,List.finRange_succ_last,List.filter_map,List.filter_append,
      List.length_map,Function.comp_def,value]

theorem card_last (n : Nat) (b : Bool) (w : Fin n → Bool) :
    card (Fin.lastCases b w)=card w+(if b then 1 else 0) := by
  rw [card_split]
  simp

def shrink : (n : Nat) → (Fin n → Bool) → Nat → Fin n → Bool
  | 0,_,_ => Fin.elim0
  | n+1,w,k =>
    if k≤card (fun i : Fin n => w i.castSucc)
    then Fin.lastCases false (shrink n (fun i => w i.castSucc) k)
    else w

theorem shrink_subset (n : Nat) (w : Fin n → Bool) (k : Nat) :
    ∀ i, shrink n w k i=true → w i=true := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    by_cases small : k≤card (fun i : Fin n => w i.castSucc)
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [shrink,small]
      · simpa [shrink,small] using ih (fun j => w j.castSucc) j
    · simp [shrink,small]

theorem shrink_card (n : Nat) (w : Fin n → Bool) (k : Nat) (bound : k≤card w) :
    card (shrink n w k)=k := by
  induction n with
  | zero => simp [card,FiniteRegions.card] at bound; simp [card,FiniteRegions.card,bound]
  | succ n ih =>
    by_cases small : k≤card (fun i : Fin n => w i.castSucc)
    · have tail := ih (fun i => w i.castSucc) small
      simpa [shrink,small,card_last] using tail
    · have split := card_split n w
      have bit : (if w (Fin.last n) then 1 else 0)≤1 := by cases w (Fin.last n) <;> decide
      have equal : card w=k := by omega
      simpa [shrink,small] using equal

theorem all_card (n : Nat) : card (fun _ : Fin n => true)=n := by
  exact (FiniteRegions.full (List.finRange n) _ (fun _ _ => rfl)).trans List.length_finRange

def ofSize (n k : Nat) := shrink n (fun _ => true) k

theorem ofSize_card (n k : Nat) (bound : k≤n) : card (ofSize n k)=k := by
  apply shrink_card
  simpa only [all_card] using bound

theorem independent_shrink (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool)
    (k : Nat) (valid : independent g w) : independent g (shrink g.n w k) := by
  intro u v different edge both
  exact valid u v different edge
    ⟨shrink_subset g.n w k u both.1,shrink_subset g.n w k v both.2⟩

def extend {n : Nat} (w : Fin n → Bool) (k : Nat) :=
  negate (shrink n (negate w) (n-k))

theorem extend_superset {n : Nat} (w : Fin n → Bool) (k : Nat) :
    ∀ i, w i=true → extend w k i=true := by
  intro i selected
  have small := shrink_subset n (negate w) (n-k) i
  cases value : shrink n (negate w) (n-k) i
  · simp [extend,negate,value]
  · have impossible := small value
    simp [negate,selected] at impossible

theorem extend_card {n : Nat} (w : Fin n → Bool) (k : Nat)
    (lower : card w≤k) (upper : k≤n) : card (extend w k)=k := by
  have total := complement_card w
  have room : n-k≤card (negate w) := by omega
  have taken := shrink_card n (negate w) (n-k) room
  have complement := complement_card (shrink n (negate w) (n-k))
  change card (extend w k)+card (shrink n (negate w) (n-k))=n at complement
  omega

theorem cover_extend (g : SymmetricGraphs.Instance) (w : Fin g.n → Bool)
    (k : Nat) (valid : cover g w) : cover g (extend w k) := by
  intro u v different edge
  rcases valid u v different edge with first | last
  · exact Or.inl (extend_superset w k u first)
  · exact Or.inr (extend_superset w k v last)

theorem ofSize_value (n k : Nat) (i : Fin n) : ofSize n k i=decide (i.val<k) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    by_cases small : k≤n
    · refine Fin.lastCases ?_ (fun j => ?_) i
      · have notLt : ¬n<k := by omega
        simp [ofSize,shrink,all_card,small,notLt]
      · simpa [ofSize,shrink,all_card,small] using ih j
    · have larger : i.val<k := by have h := i.isLt; omega
      simp [ofSize,shrink,all_card,small,larger]

theorem ofSize_card_min (n k : Nat) : card (ofSize n k)=min k n := by
  by_cases small : k≤n
  · rw [ofSize_card n k small,Nat.min_eq_left small]
  · have same : ofSize n k=(fun _ => true) := by
      funext i
      have large : i.val<k := by have bound := i.isLt; omega
      simp [ofSize_value,large]
    rw [same,all_card,Nat.min_eq_right (by omega)]

end NPFormal.FiniteSelections

