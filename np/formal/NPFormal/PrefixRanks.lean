import NPFormal.HallPrefix

set_option autoImplicit false
set_option warningAsError true

/-! A selected input writes its post-increment rank to a clique.
Only backwards step implications, the endpoint and row mutexes are needed. -/
namespace NPFormal.PrefixRanks

theorem writer {n : Nat} (state : Nat → Nat → Prop) (selected : Nat → Prop)
    (start : ∀ t, ¬ state 0 (t+1))
    (back : ∀ i t, i < n → state (i+1) (t+1) →
      state i (t+1) ∨ (selected i ∧ state i t))
    (r : Nat) (i t : Nat) (hi : i ≤ n) (hr : r < t) (ht : state i t) :
    ∃ j, j < i ∧ selected j ∧ state (j+1) (r+1) := by
  induction i generalizing t with
  | zero =>
    cases t with
    | zero => omega
    | succ u => exact False.elim (start u ht)
  | succ i ih =>
    cases t with
    | zero => omega
    | succ u =>
      have earlier : (∃ j, j < i ∧ selected j ∧ state (j+1) (r+1)) →
          ∃ j, j < i+1 ∧ selected j ∧ state (j+1) (r+1) := by
        rintro ⟨j,hj,hsel,hw⟩
        exact ⟨j,by omega,hsel,hw⟩
      rcases back i u hi ht with stay | ⟨take,prev⟩
      · exact earlier (ih _ (by omega) hr stay)
      · by_cases eq : u = r
        · subst u
          exact ⟨i,by omega,take,ht⟩
        · exact earlier (ih _ (by omega) (by omega) prev)

theorem obstruction {n k h : Nat} (state : Nat → Nat → Prop)
    (selected : Nat → Prop) (group : Nat → Fin h)
    (start : ∀ t, ¬ state 0 (t+1))
    (back : ∀ i t, i < n → state (i+1) (t+1) →
      state i (t+1) ∨ (selected i ∧ state i t))
    (mutex : ∀ i r s, i < n → state (i+1) (r+1) → state (i+1) (s+1) → r = s)
    (clique : ∀ i j, i < n → j < n → selected i → selected j → group i = group j → i = j)
    (goal : state n k) (small : h < k) : False := by
  apply HallPrefix.rectangle (fun (r : Fin (h+1)) g =>
    ∃ i, i < n ∧ selected i ∧ state (i+1) (r.val+1) ∧ group i = g)
  · intro r
    obtain ⟨i,hi,take,hw⟩ := writer state selected start back r.val n k
      (Nat.le_refl n) (by omega) goal
    exact ⟨group i,i,hi,take,hw,rfl⟩
  · rintro r s g ⟨i,hi,xi,a,gi⟩ ⟨j,hj,xj,b,gj⟩
    have eq := clique i j hi hj xi xj (gi.trans gj.symm)
    subst j
    exact Fin.ext (mutex i r.val s.val hi a b)

end NPFormal.PrefixRanks
