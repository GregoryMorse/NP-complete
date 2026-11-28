import NPFormal.CSP.StarTupleBounds
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal NPFormal.FirstTrueStar

private def checkPort {k : Nat} (i j : Fin k) (value : Bool) : Bool :=
  if j<i then !value else if j=i then value else true

private theorem checkPort_iff {k : Nat} (first port : Fin k) (value : Bool) :
    checkPort first port value=true ↔ allows first port value := by
  by_cases before : port<first
  · simp [checkPort,allows,before]
  · by_cases equal : port=first <;> simp [checkPort,allows,before,equal]

private def checkLabel {k q : Nat} (positive : 0<q) (w : Fin k → Bool) (l : Fin (k*q)) : Bool :=
  (List.finRange k).all fun i => checkPort ((WitnessEquiv.finProduct k q positive).decode l).1 i (w i)

private theorem checkLabel_iff {k q : Nat} (positive : 0<q) (w : Fin k → Bool) (l : Fin (k*q)) :
    checkLabel positive w l=true ↔ accepts (clone k q positive) w l := by
  simp [checkLabel,accepts,clone,List.all_eq_true,checkPort_iff]

private def output (k q : Nat) (positive : 0<q) : Json :=
  let gates := List.finRange (k*q)
  let codes := WitnessEquiv.finProduct k q positive
  let tables := (List.finRange k).map fun port =>
    gates.flatMap fun l => ([false,true].filter (checkPort (codes.decode l).1 port)).map
      (fun b => (if b then 1 else 0,l.val))
  let worlds := (List.range (2^k)).map fun code =>
    let w : Fin k → Bool := fun i => code.testBit i.val
    let models := (gates.filter (checkLabel positive w)).attach.map
        fun (l : {l : Fin (k*q) // l∈gates.filter (checkLabel positive w)}) =>
      have valid : checkLabel positive w l.val=true := (List.mem_filter.mp l.property).2
      let t : Fiber (clone k q positive) w := ⟨l.val,(checkLabel_iff positive w l.val).mp valid⟩
      let codec := clonedFiber w q positive
      let code := codec.encode t
      [l.val.val,code.1.val.val,code.2.val,(codec.decode code).val.val]
    models
  Json.arr #[toJson k,toJson q,toJson tables,toJson worlds]

def main : IO Unit := do
  let out ← IO.getStdout
  for k in List.range 9 do
    for q in List.finRange 3 do
      out.putStrLn (output k (q.val+1) (Nat.zero_lt_succ _)).compress
  out.flush
