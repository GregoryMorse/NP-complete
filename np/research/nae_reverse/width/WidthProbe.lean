import WidthSharp
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NaeWidth
open NPFormal FiniteRegions

variable {n : Nat} {W : Type}

open Lean

def probe (n h : Nat) (rs : List (Triple (n+1) (Bits h))) : IO Unit := do
  let xs := (CanonicalColumns.columns n).values
  let fixed := xs.map fun x => count rs (pin x)
  let other := xs.map fun x => count rs (inv (pin x))
  IO.println (toJson (fixed,other)).compress

end NaeWidth
