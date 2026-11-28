import GridWitnesses
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal GadgetSubstitution GridRows

private def axisId {m : Nat} (b : Nat) : AxisRows.Variable m → Nat
  | .inl x => b+x.val
  | .inr x => b+m+2+x.val

private def varId {k r s : Nat} : Variable k r s → Nat
  | .inl i => i.val+1
  | .inr (.inl x) => axisId (k+1) x
  | .inr (.inr x) => axisId (k+2*r+3) x

private def emitLiteral {k r s : Nat} (l : Signed (Variable k r s)) : Int :=
  if l.positive then Int.ofNat (varId l.var) else -(Int.ofNat (varId l.var))

private def ordered {k r s : Nat} (a : Variable k r s → Bool) : List Bool :=
  (List.ofFn fun i : Fin k => a (.inl i)) ++
    (List.ofFn fun i : Fin (r+2) => a (.inr (.inl (.inl i)))) ++
    (List.ofFn fun i : Fin r => a (.inr (.inl (.inr i)))) ++
    (List.ofFn fun i : Fin (s+2) => a (.inr (.inr (.inl i)))) ++
    (List.ofFn fun i : Fin s => a (.inr (.inr (.inr i))))

private def assignmentRows (k r s : Nat) : List Json :=
  if cover : k≤(r+2)*(s+2) then
    let examples := [0,k/2,k-1]
    examples.filterMap (fun i => if fits : i<k then
      let p : Fin k := ⟨i,fits⟩
      let b : Fin k → Bool := fun j => j==p || j.val=k-1
      let w := GridWitnesses.decision (r:=r) (s:=s) b cover
      let exact := GridWitnesses.exactWitnesses (r:=r) (s:=s) b cover (by
        have good : b p=true := by simp [b]
        exact ⟨p,good⟩)
      let a := w.encode ⟨p,by simp [b]⟩
      some (.arr #[toJson i,toJson (ordered a.val),toJson (w.decode a).val.val,
        toJson (ordered (exact.encode ()).val)])
    else none)
  else []

private def fixture (k r s : Nat) : Json :=
  .arr #[toJson k,toJson r,toJson s,toJson (k+2*r+2*s+4),
    toJson ((rows k r s false).map (List.map emitLiteral)),
    toJson ((rows k r s true).map (List.map emitLiteral)),toJson (assignmentRows k r s)]

def main (args : List String) : IO Unit := do
  for spec in args do
    match spec.splitOn "," with
    | [a,b,c] =>
      let some k := a.toNat? | throw (IO.userError "invalid arity")
      let some r := b.toNat? | throw (IO.userError "invalid row count")
      let some s := c.toNat? | throw (IO.userError "invalid column count")
      IO.println (fixture k r s).compress
    | _ => throw (IO.userError "expected arity,rows,columns")
