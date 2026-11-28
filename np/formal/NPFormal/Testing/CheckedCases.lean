import NPFormal.Testing.PolarityCases
import NPFormal.CliquePartitionCertificate
import NPFormal.ILPCountBounds
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option warningAsError true

namespace NPFormal.Testing.CheckedCases

def labelings (r : Nat) : (n : Nat) → List (Fin n → Fin r)
  | 0 => [Fin.elim0]
  | n+1 => (labelings r n).flatMap (fun w => (List.finRange r).map
      (fun b => Fin.lastCases (n:=n) (motive:=fun _ => Fin r) b w))

end NPFormal.Testing.CheckedCases
