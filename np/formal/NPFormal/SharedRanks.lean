import NPFormal.PrefixRanks

set_option autoImplicit false
set_option warningAsError true

/-! A flag for the ranks already reached by the count.  All counts
at or above the required rank map to the same final flag. -/
namespace NPFormal.SharedRanks

theorem reach {n p : Nat} (state : Nat → Nat → Prop)
    (flag : Nat → Prop) (written : Nat → Prop)
    (start : ∀ t, ¬ state 0 (t+1))
    (back : ∀ i t, i < n → state (i+1) (t+1) →
      state i (t+1) ∨ (state i t ∧ (t < p → written (t+1))))
    (zero : flag 0)
    (up : ∀ t, t < p → flag t → written (t+1) → flag (t+1))
    (i t : Nat) (hi : i ≤ n) (s : state i t) : flag (min t p) := by
  induction i generalizing t with
  | zero =>
    cases t with
    | zero => simpa using zero
    | succ t => exact False.elim (start t s)
  | succ i ih =>
    cases t with
    | zero => simpa using zero
    | succ t =>
      rcases back i t hi s with same | ⟨step,w⟩
      · exact ih _ (by omega) same
      have prev := ih _ (by omega) step
      by_cases active : t < p
      · rw [Nat.min_eq_left (Nat.le_of_lt active)] at prev
        rw [Nat.min_eq_left active]
        exact up t active prev (w active)
      · rwa [show min (t+1) p = min t p by omega]

/-- Every flag carries all lower demands, including those never
read individually during the last saturated transitions. -/
theorem finish {h : Nat} (flag : Nat → Prop)
    (cell : Fin (h+1) → Fin h → Prop)
    (down : ∀ t, t ≤ h → flag (t+1) → flag t)
    (row : ∀ i : Fin (h+1), flag (i.val+1) → ∃ j, cell i j)
    (mutex : ∀ i r j, cell i j → cell r j → i = r)
    (last : flag (h+1)) : False := by
  apply HallPrefix.rectangle cell _ mutex
  have lower (d : Nat) (hd : d ≤ h+1) : flag (h+1-d) := by
    induction d with
    | zero => exact last
    | succ d ih =>
      apply down _ (by omega)
      rw [show h+1-(d+1)+1 = h+1-d by omega]
      exact ih (by omega)
  intro r
  apply row
  have f := lower (h-r.val) (by omega)
  rwa [show h+1-(h-r.val) = r.val+1 by omega] at f

def additions (n k h : Nat) : Nat :=
  let p := h+1
  let writes := p*(n-k+1)
  let reads := p*n
  let mutexes := h*(h*p/2)
  let links := h*p+p+h
  writes + reads + mutexes + links + 2*k*(n-k+1) + 2*p + HallPrefix.additions h

set_option maxRecDepth 4096

example : additions 256 68 67 = 1307192 := by decide +kernel
example : additions 256 70 69 = 1423899 := by decide +kernel
example : additions 256 71 67 = 1307696 := by decide +kernel

end NPFormal.SharedRanks
