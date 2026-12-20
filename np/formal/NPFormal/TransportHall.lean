import NPFormal.HallPrefix
import NPFormal.TransportCost

set_option autoImplicit false
set_option warningAsError true

/-! Payment ranks for additive transport. This connects the per-token
distance inequalities to a Hall rectangle, including early goals. -/
namespace NPFormal.TransportHall

variable {I : Type}

def paid (hit : I → Nat → Nat) (i : I) : Nat → Nat
  | 0 => 0
  | n+1 => paid hit i n + hit i n

theorem progress (hit dist : I → Nat → Nat)
    (step : ∀ i t, dist i t ≤ dist i (t+1) + hit i t)
    (i : I) (t : Nat) :
    dist i 0 ≤ paid hit i t + dist i t := by
  induction t with
  | zero => simp [paid]
  | succ t ih =>
    rw [paid]
    have := step i t
    omega

/-- A rank r below the paid total has a first attainment, regardless
of whether the same token also receives later payments. -/
theorem first (hit : I → Nat → Nat) (cap : ∀ i t, hit i t ≤ 1)
    (i : I) (r t : Nat) (enough : r < paid hit i t) :
    ∃ k, k < t ∧ paid hit i k = r ∧ hit i k = 1 := by
  induction t with
  | zero => simp [paid] at enough
  | succ t ih =>
    by_cases h : r < paid hit i t
    · obtain ⟨k,hk,pay,one⟩ := ih h
      exact ⟨k,by omega,pay,one⟩
    rw [paid] at enough
    have := cap i t
    exact ⟨t,by omega,by omega,by omega⟩

/-- Each row names one token and one zero-based rank. A proper subset
of the available ranks suffices when the initial sum exceeds n+1. -/
theorem impossible {n stop : Nat} (hit dist : I → Nat → Nat)
    (step : ∀ i t, dist i t ≤ dist i (t+1) + hit i t)
    (cap : ∀ i t, hit i t ≤ 1)
    (exclusive : ∀ i j t, hit i t = 1 → hit j t = 1 → i = j)
    (tok : Fin (n+1) → I) (rank : Fin (n+1) → Nat)
    (different : ∀ a b, tok a = tok b → rank a = rank b → a = b)
    (demand : ∀ a, rank a < dist (tok a) 0)
    (goal : ∀ i, dist i stop = 0) (deadline : stop ≤ n) : False := by
  apply HallPrefix.rectangle (n := n)
    (fun a t => paid hit (tok a) t.val = rank a ∧ hit (tok a) t.val = 1)
  · intro a
    have p := progress hit dist step (tok a) stop
    rw [goal, Nat.add_zero] at p
    obtain ⟨k,hk,u,v⟩ := first hit cap (tok a) (rank a) stop
      (Nat.lt_of_lt_of_le (demand a) p)
    exact ⟨⟨k,by omega⟩,u,v⟩
  · intro a b t ha hb
    have e := exclusive _ _ _ ha.2 hb.2
    apply different a b e
    rw [← ha.1, ← hb.1, e]

example : HallPrefix.additions 33 = 129569 := by decide

end NPFormal.TransportHall
