import TightCoverBudget
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionBidirectedView
open TightCoverBudget

inductive Walk {V : Type} (arc : V → V → Prop) (cut : V → Bool) : V → V → Prop where
  | step {a b : V} : arc a b → cut a=false → cut b=false → Walk arc cut a b
  | append {a b c : V} : Walk arc cut a b → Walk arc cut b c → Walk arc cut a c

def Acyclic {V : Type} (arc : V → V → Prop) (cut : V → Bool) : Prop := ∀ a,¬Walk arc cut a a

def base {n : Nat} (arcs : Edges n) : Edges n := arcs.filter (fun (a,b) => decide (a<b))

def checked {n : Nat} (arcs : Edges n) : Bool :=
  arcs.all (fun (a,b) => decide (a≠b) && decide ((b,a)∈arcs))

theorem checked_iff {n : Nat} (arcs : Edges n) : checked arcs=true ↔
    ∀ e∈arcs,e.1≠e.2 ∧ (e.2,e.1)∈arcs := by
  simp only [checked,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem acyclic_iff {n : Nat} (arcs : Edges n) (accepted : checked arcs=true) (w : Fin n → Bool) :
    Acyclic (fun a b => (a,b)∈arcs) w ↔ covers (base arcs) w := by
  have symmetry := (checked_iff arcs).mp accepted
  constructor
  · intro dag ⟨a,b⟩ member
    have forward := (List.mem_filter.mp member).1
    have backward := (symmetry (a,b) forward).2
    cases ha : w a <;> cases hb : w b <;> simp
    exact dag a (Walk.append (Walk.step forward ha hb) (Walk.step backward hb ha))
  · intro cover
    have noStep (a b : Fin n) (arc : (a,b)∈arcs) (ha : w a=false) (hb : w b=false) : False := by
      by_cases ordered : a<b
      · have used := cover (a,b) (List.mem_filter.mpr ⟨arc,decide_eq_true ordered⟩)
        simp [ha,hb] at used
      · have other := symmetry (a,b) arc
        have different : a.val≠b.val := fun h => other.1 (Fin.ext h)
        have back : b<a := by
          change ¬a.val<b.val at ordered
          change b.val<a.val
          omega
        have used := cover (b,a) (List.mem_filter.mpr ⟨other.2,decide_eq_true back⟩)
        simp [ha,hb] at used
    have none (a b : Fin n) (walk : Walk (fun u v => (u,v)∈arcs) w a b) : False := by
      induction walk with
      | step arc left right => exact noStep _ _ arc left right
      | append _ _ bad _ => exact bad
    exact fun a => none a a

def witnesses {n : Nat} (arcs : Edges n) (proof : checked arcs=true) (budget : Int) :
    WitnessEquiv {w // Acyclic (fun a b => (a,b)∈arcs) w ∧ (selectedCount w : Int)≤budget}
      {w // covers (base arcs) w ∧ (selectedCount w : Int)≤budget} :=
  (WitnessEquiv.refl (Fin n → Bool)).restrict _ _
    (fun w => and_congr (acyclic_iff arcs proof w) Iff.rfl)

end NPFormal.DeletionBidirectedView
