import NPFormal.PlanningProjection

set_option autoImplicit false
set_option warningAsError true

/-! A stationary action transports labelled tokens. A projected move can
charge one token, independently of the size of the underlying permutation.
The Python audit checks the CNF premises and the tables separately. -/

namespace NPFormal.TransportCost

open PlanningProjection

variable {S I : Type} {step : S → S → Prop}

private theorem zeroSum (f : I → Nat) (xs : List I) (h : ∀ i ∈ xs, f i = 0) :
    (xs.map f).sum = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun i hi => h i (by simp [hi])), Nat.zero_add]

/-- At most one listed token can occupy the charged departure position. -/
theorem oneCharge {P : Type} [DecidableEq P] (pos : I → P) (pay : P)
    (inj : ∀ i j, pos i = pos j → i = j)
    (tokens : List I) (distinct : tokens.Nodup) :
    (tokens.map fun i => if pos i = pay then 1 else 0).sum ≤ 1 := by
  induction tokens with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨outside, nodup⟩ := List.nodup_cons.mp distinct
    by_cases h : pos i = pay
    · have zero : ∀ j ∈ tail, (if pos j = pay then 1 else 0 : Nat) = 0 := by
        intro j hj
        have ne : pos j ≠ pay := fun e => outside ((inj j i (e.trans h.symm)) ▸ hj)
        simp [ne]
      have z : (tail.map fun j => if pos j = pay then 1 else 0).sum = 0 :=
        zeroSum _ tail zero
      simp [h,z]
    · simpa [h] using ih nodup

theorem addCosts (tokens : List I) (before after charge : I → Nat)
    (localBound : ∀ i, before i ≤ after i + charge i) :
    (tokens.map before).sum ≤ (tokens.map after).sum + (tokens.map charge).sum := by
  induction tokens with
  | nil => simp
  | cons i tail ih =>
    simp only [List.map_cons, List.sum_cons]
    have := localBound i
    omega

/-- Each unit-cost move can lower the sum of all token potentials by at
most one. A word ending at a zero-potential goal must pay the initial sum. -/
theorem lowerBound (tokens : List I) (cost : S → I → Nat)
    (charge : S → S → I → Nat)
    (localBound : ∀ s t, step s t → ∀ i, cost s i ≤ cost t i + charge s t i)
    (unit : ∀ s t, step s t → (tokens.map (charge s t)).sum ≤ 1)
    {s t : S} {k : Nat} (path : Within step k s t) :
    (tokens.map (cost s)).sum ≤ (tokens.map (cost t)).sum + k := by
  induction path with
  | stop => omega
  | @next n x y z move _ ih =>
    have a := addCosts tokens (cost x) (cost y) (charge x y) (localBound x y move)
    have b := unit x y move
    omega

def shortCosts : List Nat :=
  [0,0,0,0,1,1,3,3,1,1,2,2,3,1,1,0,2,2,2,2,2,5,1,0]

def longCosts : List Nat :=
  [0,0,0,0,1,1,3,3,1,1,2,2,3,1,1,1,2,2,2,2,2,5,1,0]

example : shortCosts.sum = 35 ∧ longCosts.sum = 36 := by decide

theorem shortImpossible (tokens : List I) (cost : S → I → Nat)
    (charge : S → S → I → Nat)
    (localBound : ∀ s t, step s t → ∀ i, cost s i ≤ cost t i + charge s t i)
    (unit : ∀ s t, step s t → (tokens.map (charge s t)).sum ≤ 1)
    {s t : S} {k : Nat} (initial : tokens.map (cost s) = shortCosts)
    (goal : (tokens.map (cost t)).sum = 0) (deadline : k ≤ 33) :
    ¬ Within step k s t := by
  intro path
  have bound := lowerBound tokens cost charge localBound unit path
  rw [initial,goal,show shortCosts.sum = 35 from by decide] at bound
  omega

end NPFormal.TransportCost
