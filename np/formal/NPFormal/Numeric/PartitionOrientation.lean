import NPFormal.Numeric.PartitionForward
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionOrientation
open PartitionCore

def factor (n : Nat) : Nat := if n=0 then 1 else 2

theorem factor_positive (n : Nat) : 0<factor n := by
  unfold factor
  split <;> decide

/-- A uniform witness contract, including the exceptional empty orientation. -/
def witnesses {n : Nat} (items : Fin n → Nat) :
    WitnessEquiv (Model items × Fin (factor n)) (RawModel items) := by
  cases n with
  | zero =>
    change WitnessEquiv (Model items × Fin 1) (RawModel items)
    exact (unitProduct (Model items)).trans
      ((WitnessEquiv.refl (Fin 0 → Bool)).restrict
        (fun w => truth items w=true) (fun w => raw items w=true) (fun _ => Iff.rfl))
  | succ n =>
    change WitnessEquiv (Model items × Fin 2) (RawModel items)
    exact ((WitnessEquiv.refl (Model items)).product WitnessEquiv.boolFin.symm).trans (phaseWitnesses items)

def problem : Problem where
  Instance := PartitionSum.Instance
  Witness p := Fin p.n → Bool
  valid p w := raw p.items w=true

def reduction : UniformReduction NumericILP.sumProblem problem where
  map := PartitionForward.output
  factor p := factor (PartitionForward.output p).n
  positive p := factor_positive (PartitionForward.output p).n
  witnesses p := (witnesses (PartitionForward.output p).items).symm.trans
    ((PartitionForward.witnesses p).symm.product (WitnessEquiv.refl _))

end NPFormal.PartitionOrientation
