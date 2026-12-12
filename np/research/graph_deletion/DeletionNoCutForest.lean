import DeletionForestValidity
import DeletionConstantCNF
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionNoCutForest
open TightCoverBudget (Edges)
open DeletionForestValidity (Active Forest Live Ordered initial scan)
open DeletionForestMerge (update)
open DeletionConstantCNF (blank)

abbrev Labels (n : Nat) := Vector (Fin n) n

def linked {n : Nat} (labels : Labels n) (a b : Fin n) : Bool :=
  decide (labels[a.val] = labels[b.val])

def moveLabel {n : Nat} (u v label : Fin n) : Fin n :=
  if label = u then v else label

theorem move_iff {n : Nat} (u v a b : Fin n) :
    moveLabel u v a = moveLabel u v b ↔ a = b ∨ (a = u ∧ v = b) ∨ (a = v ∧ u = b) := by
  by_cases ha : a = u
  · subst a
    by_cases hb : b = u
    · subst b
      simp [moveLabel]
    · simp [moveLabel,hb,Ne.symm hb]
  · by_cases hb : b = u
    · subst b
      simp [moveLabel,ha]
    · simp [moveLabel,ha,hb,Ne.symm hb]

def merge {n : Nat} (labels : Labels n) (u v : Fin n) : Labels n :=
  Vector.ofFn (fun a => moveLabel labels[u.val] labels[v.val] labels[a.val])

theorem link_merge {n : Nat} (labels : Labels n) (u v : Fin n) :
    linked (merge labels u v) = update (linked labels) true u v := by
  funext a b
  apply Bool.eq_iff_iff.mpr
  simp only [linked,merge,Vector.getElem_ofFn,
    decide_eq_true_eq,update,Bool.true_and,Bool.and_eq_true,Bool.or_eq_true,move_iff]

/-- Each edge either joins two previously distinct components or closes a cycle. -/
def check {n : Nat} (labels : Labels n) : Edges n → Bool
  | [] => true
  | e::rest => if linked labels e.1 e.2 then false else check (merge labels e.1 e.2) rest

theorem check_agrees {n : Nat} (labels : Labels n) (edges : Edges n) :
    check labels edges = scan (linked labels) blank edges := by
  induction edges generalizing labels with
  | nil => rfl
  | cons e tail ih =>
    have active : Active e (blank : Fin n → Bool) = true :=
      (DeletionForestValidity.active_truth e blank).mpr ⟨rfl,rfl⟩
    rw [check,scan,active,← link_merge]
    cases known : linked labels e.1 e.2
    · simpa [known] using ih (merge labels e.1 e.2)
    · simp

def forest {n : Nat} (edges : Edges n) : Bool := check (Vector.ofFn id) edges

theorem forest_iff {n : Nat} (edges : Edges n) (ordered : Ordered edges) :
    forest edges = true ↔ Forest (Live edges blank) := by
  have unique : linked (Vector.ofFn (id : Fin n → Fin n)) = initial := by
    funext a b
    simp [linked,initial]
  rw [forest,check_agrees,unique]
  exact DeletionForestValidity.valid_initial edges blank ordered

end NPFormal.DeletionNoCutForest
