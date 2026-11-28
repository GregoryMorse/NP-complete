/-
Copyright (c) 2026 Pierre Senellart. All rights reserved.
Released under Apache 2.0 license as described in licenses/Apache-2.0.txt.
Authors: Pierre Senellart

Adapted 2026-10-27 from OccurrencePrefix.lean in descriptive-complexity,
commit fc068f65d3c07d48539238f54afccd7c5da240fc. The occurrence-ordered
Prop formulation is replaced by executable Boolean lists. Prefixes are
allocated only for clauses longer than three, matching Python R02P.
All proofs below are checked anew; no upstream theorem is imported.
-/
import Std
set_option linter.unusedSimpArgs false

namespace NPFormal

/-- The three actual clauses for z iff (a or b). -/
def orGate (a b z : Bool) : Prop :=
  (a || b || !z) = true ∧ (!a || z) = true ∧ (!b || z) = true

theorem orGate_iff (a b z : Bool) : orGate a b z ↔ z = (a || b) := by
  cases a <;> cases b <;> cases z <;> simp [orGate]

/-- Auxiliary truth values, in the allocation order of R02P. -/
def prefixValues (xs : List Bool) : List Bool :=
  match xs with
  | a :: b :: c :: d :: tail =>
    let z := a || b
    z :: prefixValues (z :: c :: d :: tail)
  | _ => []
termination_by xs.length
decreasing_by simp_all <;> omega

/-- Satisfaction of the emitted gate clauses and final width-at-most-three
clause. Extra or missing auxiliary values are rejected. -/
def splitHolds (xs aux : List Bool) : Prop :=
  match xs, aux with
  | a :: b :: c :: d :: tail, z :: zs =>
    orGate a b z ∧ splitHolds (z :: c :: d :: tail) zs
  | _ :: _ :: _ :: _ :: _, [] => False
  | _, _ => aux = [] ∧ xs.any id = true
termination_by xs.length
decreasing_by simp_all <;> omega

/-- Each true clause has exactly its deterministic prefix extension. -/
theorem splitHolds_iff (xs aux : List Bool) :
    splitHolds xs aux ↔ aux = prefixValues xs ∧ xs.any id = true := by
  have claim : ∀ n, ∀ ys : List Bool, ys.length = n → ∀ zs,
      splitHolds ys zs ↔ zs = prefixValues ys ∧ ys.any id = true := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys hlen zs
      match ys with
      | [] => simp [splitHolds, prefixValues]
      | [a] => simp [splitHolds, prefixValues]
      | [a,b] => simp [splitHolds, prefixValues]
      | [a,b,c] => simp [splitHolds, prefixValues]
      | a :: b :: c :: d :: tail =>
        have ihShort (z : Bool) (rest : List Bool) :
            splitHolds (z :: c :: d :: tail) rest ↔
              rest = prefixValues (z :: c :: d :: tail) ∧
                (z :: c :: d :: tail).any id = true :=
          ih _ (by simp only [List.length_cons] at hlen ⊢; omega) _ rfl rest
        cases zs with
        | nil => simp [splitHolds, prefixValues]
        | cons z rest =>
          rw [splitHolds, orGate_iff]
          constructor
          · rintro ⟨rfl, h⟩
            obtain ⟨hz, ht⟩ := (ihShort (a || b) rest).mp h
            refine ⟨?_, ?_⟩
            · simp only [prefixValues, List.cons.injEq, true_and]; exact hz
            · simpa only [List.any_cons, id_eq, Bool.or_assoc] using ht
          · rintro ⟨haux, ht⟩
            rw [prefixValues] at haux
            have hz : z = (a || b) := (List.cons.inj haux).1
            subst z
            refine ⟨rfl, (ihShort (a || b) rest).mpr ⟨?_, ?_⟩⟩
            · exact (List.cons.inj haux).2
            · simpa only [List.any_cons, id_eq, Bool.or_assoc] using ht
  exact claim xs.length xs rfl aux

theorem prefixValues_length (xs : List Bool) :
    (prefixValues xs).length = xs.length - 3 := by
  match xs with
  | [] => simp [prefixValues]
  | [_] => simp [prefixValues]
  | [_,_] => simp [prefixValues]
  | [_,_,_] => simp [prefixValues]
  | a :: b :: c :: d :: tail =>
    simp only [prefixValues, List.length_cons]
    rw [prefixValues_length]
    simp only [List.length_cons]
    omega
termination_by xs.length
decreasing_by simp_all <;> omega

end NPFormal
