import NPFormal.CountCubes
set_option Elab.async false
namespace NPFormal.ThreeClauseSpectrum

def feasible (a b c ab ac bc t : Nat) : Prop :=
  t ≤ ab ∧ t ≤ ac ∧ t ≤ bc ∧ ab+ac ≤ a+t ∧ ab+bc ≤ b+t ∧ ac+bc ≤ c+t
instance (a b c ab ac bc t : Nat) : Decidable (feasible a b c ab ac bc t) := by unfold feasible; infer_instance

def value (a b c ab ac bc t : Nat) (p q r : Bool) : Int :=
  let u := a+b+c-ab-ac-bc+t
  (2:Int)^u - 2^(u-a) - 2^(u-b) - 2^(u-c) +
    (if p then 2^(u-(a+b-ab)) else 0) + (if q then 2^(u-(a+c-ac)) else 0) +
    (if r then 2^(u-(b+c-bc)) else 0) - if p && q && r then 1 else 0

/-- This finite superset deliberately does not assume every sign flag is realizable. -/
def Excluded (a b : Fin 4) : Prop := ∀ (c ab ac bc t : Fin 4) (p q r : Bool),
  feasible a.val b.val c.val ab.val ac.val bc.val t.val →
  (ab.val=0 → p=true) → (ac.val=0 → q=true) → (bc.val=0 → r=true) →
  value a.val b.val c.val ab.val ac.val bc.val t.val p q r ≤ 0 ∨
    value a.val b.val c.val ab.val ac.val bc.val t.val p q r % 31 ≠ 0
end NPFormal.ThreeClauseSpectrum
