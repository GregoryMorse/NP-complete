import NPFormal.CSP.VariableOneHot
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WalkOneHotCost
open VariableOneHot

def pairCount (d : Nat) : Nat := d*(d-1)/2
def raw (d : Nat) : Cost := blockCost (fun _ => false) d
def compact (d : Nat) : Cost := blockCost (fun _ => true) d

theorem pair_succ (d : Nat) : pairCount (d+1)=pairCount d+d := by
  simp only [pairCount,← FinitePairCounts.pairs_length,FinitePairCounts.pairs_succ]

theorem small_equal (d : Nat) (small : d≤3) : raw d=compact d := by
  simp [raw,compact,blockCost,OneHotPrograms.clauses,OneHotPrograms.occurrences,small,
    Nat.min_eq_right small,Nat.sub_eq_zero_of_le small]

theorem small_raw_cost (d : Nat) (low : 4≤d) (high : d≤6) :
    (raw d).helpers<(compact d).helpers ∧ (raw d).clauses≤(compact d).clauses ∧
      (raw d).occurrences≤(compact d).occurrences := by
  have cases : d=4 ∨ d=5 ∨ d=6 := by omega
  rcases cases with rfl | rfl | rfl <;> decide

theorem large_pair_cost (d : Nat) (large : 7≤d) :
    4*d-8<1+pairCount d ∧ 9*d-18<d+2*pairCount d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 7+(k+1)=7+k+1 by omega,pair_succ]
    omega

theorem large_tradeoff (d : Nat) (large : 7≤d) :
    (raw d).helpers<(compact d).helpers ∧ (compact d).clauses<(raw d).clauses ∧
      (compact d).occurrences<(raw d).occurrences ∧ (compact d).width<(raw d).width := by
  have high : ¬d≤3 := by omega
  have wide : 3≤d := by omega
  have bounds := large_pair_cost d large
  unfold pairCount at bounds
  simp only [raw,compact,blockCost,Bool.false_eq_true,ite_false,ite_true,OneHotPrograms.clauses,
    OneHotPrograms.occurrences,ite_eq_right high,Nat.min_eq_left wide]
  omega

def ParetoLE (a b : Cost) : Prop :=
  a.helpers≤b.helpers ∧ a.clauses≤b.clauses ∧ a.occurrences≤b.occurrences ∧ a.width≤b.width

def WithinWidth (budget : Nat) (a : Cost) : Prop := a.width≤budget

/-- For the menu of registered one-hot layouts, a cap of at least three
allows only the compact layout at arities greater than the cap. -/
theorem width_forces_compact (d budget : Nat) (room : 3≤budget) (wide : budget<d) :
    WithinWidth budget (compact d) ∧ ¬WithinWidth budget (raw d) := by
  simp [WithinWidth,compact,raw,blockCost,Nat.le_of_lt (Nat.lt_of_le_of_lt room wide),room,Nat.not_le.mpr wide]

/-- At arities four through six the raw layout is componentwise minimum
among the two layouts once the width cap admits it and width is fixed as a constraint. -/
theorem width_admissible_small_minimum (d budget : Nat) (low : 4≤d) (high : d≤6) (room : d≤budget)
    (candidate : Cost) (comesFromMenu : candidate=raw d ∨ candidate=compact d) :
    WithinWidth budget (raw d) ∧ (raw d).helpers≤candidate.helpers ∧
      (raw d).clauses≤candidate.clauses ∧ (raw d).occurrences≤candidate.occurrences := by
  have fits : WithinWidth budget (raw d) := by simpa [WithinWidth,raw,blockCost] using room
  rcases comesFromMenu with eq | eq
  · rw [eq]; exact ⟨fits,Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  · rw [eq]
    have cmp := small_raw_cost d low high
    exact ⟨fits,Nat.le_of_lt cmp.1,cmp.2.1,cmp.2.2⟩

theorem width_admissible_large_frontier (d budget : Nat) (large : 7≤d) (room : d≤budget) :
    WithinWidth budget (raw d) ∧ WithinWidth budget (compact d) ∧
      ¬ParetoLE (raw d) (compact d) ∧ ¬ParetoLE (compact d) (raw d) := by
  have cmp := large_tradeoff d large
  refine ⟨?_,?_,fun h => (Nat.not_le_of_lt cmp.2.1) h.2.1,fun h => (Nat.not_le_of_lt cmp.1) h.1⟩
  · simpa [WithinWidth,raw,blockCost] using room
  · simpa [WithinWidth,compact,blockCost] using Nat.le_trans (Nat.min_le_right 3 d) room

end NPFormal.WalkOneHotCost
