import NPFormal.HamiltonianCosts
import NPFormal.Testing.GraphCases
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.Testing.TourCases
open PermutationMatrix HamiltonianMatrix

def acceptDecision (g : WeightedTours.Instance) (p : Permutation g.n) : Decidable (WeightedTours.accepts g p) := by
  unfold WeightedTours.accepts
  split
  · unfold WeightedTours.Valid Rooted Oriented
    infer_instance
  · infer_instance

def triangleWeight (a b c : Fin 4) (u v : Fin 3) : Nat :=
  if u=v then 0 else if u.val+v.val=1 then a.val else if u.val+v.val=2 then b.val else c.val

def triangle (a b c : Fin 4) (budget : Fin 16) : WeightedTours.Instance where
  n := 3
  weight := triangleWeight a b c
  budget := budget.val
  weightBits := 2
  budgetBits := 4
  weightBitsPositive := by decide
  budgetBitsPositive := by decide
  weightsFit u v := by
    unfold triangleWeight
    split
    · decide
    · split
      · exact a.isLt
      · split
        · exact b.isLt
        · exact c.isLt
  budgetFits := budget.isLt
  symmetric u v := by simp [triangleWeight,eq_comm,Nat.add_comm]
  diagonal u := by simp [triangleWeight]

def minimum (a b c : Fin 4) : Nat := min a.val (min b.val c.val)

theorem triangle_lower (a b c : Fin 4) (budget : Fin 16) (u v : Fin 3) (different : u≠v) :
    minimum a b c≤(triangle a b c budget).weight u v := by
  have first := Nat.min_le_left a.val (min b.val c.val)
  have middle := Nat.min_le_right a.val (min b.val c.val)
  have second := Nat.le_trans middle (Nat.min_le_left b.val c.val)
  have third := Nat.le_trans middle (Nat.min_le_right b.val c.val)
  change minimum a b c≤triangleWeight a b c u v
  unfold triangleWeight
  split
  · next same => exact False.elim (different same)
  · split
    · exact first
    · split
      · exact second
      · exact third

end NPFormal.Testing.TourCases
