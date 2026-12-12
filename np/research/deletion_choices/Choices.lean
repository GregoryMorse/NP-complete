import Std
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2400000

namespace DeletionChoices

inductive Family where | directed | forest | odd
  deriving DecidableEq, Repr

/-- Per-coordinate lower envelope. The odd part need only be classified as
one or greater than one. The two-choice forest exception is handled separately. -/
def price (g : Family) (edge : Bool) (b : Nat) (extra : Bool) : Nat :=
  match g with
  | .directed => 2*b + if extra then 3 else 0
  | .forest => 2*b + 2*(b%2) +
                if extra && b%2 == 0 then 3 else 0
  | .odd => (if edge then (7*b+1)/2 + (if b = 1 then 1 else 0) else 3*b + b%2) +
              if extra then 3 else 0

def penalty (g : Family) (r : Nat) : Bool :=
  match g with
  | .directed => false
  | .forest => r == 2
  | .odd => r%2 == 0

def due (g : Family) (edge : Bool) (r : Nat) : Nat :=
  r + if penalty g r then (if edge then 3 else 2) else 0

theorem split_price (g : Family) (e : Bool) (a b : Nat) (p q : Bool) :
    price g e (a+b) (p || q) ≤ price g e a p + price g e b q := by
  cases g <;> cases e <;> cases p <;> cases q <;> simp [price] <;> (repeat' split) <;> omega

theorem power (n : Nat) (h : 4 ≤ n) : 4*n ≤ 2^n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hn : n=3
    · subst n; decide
    · have := ih (by omega)
      rw [Nat.pow_succ]
      omega

theorem single (g : Family) (e : Bool) (b t : Nat) (r : Nat)
    (form : r = 2^b*(2*t+1)) (h : 2 ≤ r) :
    price g e b (decide (t > 0)) ≤ due g e r := by
  have large : 4 ≤ b → 4*b ≤ r := by
    intro hb
    rw [form, Nat.mul_add, Nat.mul_one]
    have := power b hb
    omega
  have even : b > 0 → r%2=0 := by
    intro hb
    cases b with
    | zero => omega
    | succ b =>
      rw [form, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc]
      omega
  have small : (b=0 → r=2*t+1) ∧ (b=1 → r=2*(2*t+1)) ∧
               (b=2 → r=4*(2*t+1)) ∧ (b=3 → r=8*(2*t+1)) := by
    refine ⟨?_,?_,?_,?_⟩ <;> intro eq <;> subst b <;> simpa using form
  have premium : 4 ≤ b → t > 0 → 4*b+3 ≤ r := by
    intro hb ht
    have := power b hb
    have high := Nat.mul_le_mul_left (2^b) (show 3 ≤ 2*t+1 by omega)
    rw [← form] at high
    omega
  have cases' : b=0 ∨ b=1 ∨ b=2 ∨ b=3 ∨ 4 ≤ b := by omega
  cases g <;> cases e <;> simp [price, due, penalty] <;> (repeat' split) <;> omega

theorem decompose (r : Nat) (hr : 0 < r) : ∃ b t : Nat, r = 2^b*(2*t+1) := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases h : r%2=0
    · obtain ⟨b,t,eq⟩ := ih (r/2) (by omega) (by omega)
      refine ⟨b+1,t,?_⟩
      rw [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_assoc, ← eq]
      omega
    · exact ⟨0,r/2,by simp; omega⟩

theorem combine {u v : Nat} (hu : u%2=1) (hv : v%2=1) :
    (u*v)%2=1 ∧ decide (u*v > 1) = (decide (u > 1) || decide (v > 1)) := by
  constructor
  · rw [Nat.mul_mod,hu,hv]
  · have hlo := Nat.mul_le_mul_left u (show 1 ≤ v by omega)
    have hhi := Nat.mul_le_mul_right v (show 1 ≤ u by omega)
    by_cases a : u=1
    · simp [a]
    · have h : u*v > 1 := by omega
      simp [h, show u>1 by omega]

/-- Arbitrarily many single-deletion components and arbitrary positive radices. -/
theorem aggregate (g : Family) (e : Bool) (rs : List Nat) (h : ∀ r ∈ rs, 2 ≤ r) :
    ∃ b u : Nat, rs.prod = 2^b*u ∧ u%2=1 ∧
      price g e b (decide (u>1)) ≤ (rs.map (due g e)).sum := by
  induction rs with
  | nil => exact ⟨0,1,by simp,by decide,by cases g <;> cases e <;> decide⟩
  | cons r rs ih =>
    have hr := h r (List.mem_cons_self ..)
    obtain ⟨b,t,eq⟩ := decompose r (by omega)
    obtain ⟨c,u,p,odd,bound⟩ := ih (fun s mem => h s (List.mem_cons_of_mem _ mem))
    obtain ⟨parity,extra⟩ := combine (u:=2*t+1) (by omega) odd
    refine ⟨b+c,(2*t+1)*u,?_,parity,?_⟩
    · rw [List.prod_cons,eq,p,Nat.pow_add,Nat.mul_mul_mul_comm]
    · rw [extra,show decide (2*t+1>1) = decide (t>0) by simp,List.map_cons,List.sum_cons]
      exact Nat.le_trans (split_price ..) (Nat.add_le_add (single g e b t r eq hr) bound)

theorem power_order {a b d u : Nat} (hu : u%2=1) (h : 2^a*d = 2^b*u) :
    a ≤ b ∧ (a=b → d=u) := by
  constructor
  · apply Classical.byContradiction
    intro bad
    obtain ⟨c,eq⟩ := Nat.exists_eq_add_of_le (show b+1 ≤ a by omega)
    rw [eq, Nat.pow_add, Nat.pow_succ, Nat.mul_assoc, Nat.mul_assoc] at h
    have := Nat.eq_of_mul_eq_mul_left (show 0 < 2^b by exact Nat.pow_pos (by decide)) h
    omega
  · intro eq
    rw [eq] at h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pow_pos (by decide)) h

def minimum (g : Family) (e : Bool) (a : Nat) (strict : Bool) : Nat :=
  if strict then min (price g e a true) (price g e (a+1) false)
  else if g = .forest ∧ e ∧ a=1 then 5 else price g e a false

theorem lower (g : Family) (e : Bool) (rs : List Nat) (h : ∀ r ∈ rs, 2 ≤ r)
    (a d : Nat) (pos : 0 < d) (count : rs.prod = 2^a*d) :
    minimum g e a (decide (d>1)) ≤ (rs.map (due g e)).sum := by
  by_cases special : g = .forest ∧ e ∧ a=1 ∧ d=1
  · obtain ⟨rfl,he,rfl,rfl⟩ := special
    cases rs with
    | nil => simp at count
    | cons r rs =>
      have hr := h r (List.mem_cons_self ..)
      have eq : r=2 := by
        simp only [List.prod_cons,Nat.pow_one,Nat.mul_one] at count
        have nz : rs.prod ≠ 0 := by intro bad; simp [bad] at count
        have := Nat.mul_le_mul_left r (show 1 ≤ rs.prod by omega)
        omega
      rw [he,eq,List.map_cons,List.sum_cons]
      exact Nat.le_add_right 5 _
  obtain ⟨b,u,p,odd,bound⟩ := aggregate g e rs h
  obtain ⟨le,same⟩ := power_order odd (count.symm.trans p)
  apply Nat.le_trans _ bound
  by_cases eq : a=b
  · subst b
    have cond : ¬(g = .forest ∧ e ∧ a = 1) ∨ u > 1 := by
      by_cases wide : u > 1
      · exact Or.inr wide
      · exact Or.inl (fun x => special ⟨x.1,x.2.1,x.2.2,by omega⟩)
    rw [same rfl]
    simp only [minimum]
    split
    · rename_i h1
      rw [h1]
      exact Nat.min_le_left ..
    · rename_i h1
      simp at h1
      simp [show ¬1 < u by omega,cond.resolve_right (by omega)]
  · have mono : price g e (a+1) false ≤ price g e b (decide (u>1)) := by
      cases g <;> cases e <;> simp [price] <;> (repeat' split) <;> omega
    have exactCase : d ≠ 1 := by
      intro one
      obtain ⟨bad,_⟩ := power_order (u:=d) (by omega) (p.symm.trans count)
      omega
    simpa [minimum,show d>1 by omega] using
      Nat.le_trans (Nat.min_le_right (price g e a true) _) mono

end DeletionChoices
