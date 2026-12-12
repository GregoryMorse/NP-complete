import CutDivision
import Lean.Data.Json
set_option autoImplicit false
set_option warningAsError true

open Lean NPFormal

namespace NPFormal.OddCliqueFixtures
open CutBridge CutDivision

structure Request where
  n : Nat
  edges : List (Nat × Nat)
  threshold : Int
  deriving FromJson

def readEdge (n : Nat) (e : Nat × Nat) : Except String (Edge n) :=
  if h : e.1<e.2 ∧ e.2<n then
    .ok ⟨⟨e.1,Nat.lt_trans h.1 h.2⟩,⟨e.2,h.2⟩,h.1⟩
  else .error "not an ordered edge in the declared universe"

def readSource (r : Request) : Except String CutBridge.Instance := do
  let edges ← r.edges.mapM (readEdge r.n)
  return ⟨r.n,edges,r.threshold⟩

def ilpData (q : BinaryILP.Instance) : Json := Json.mkObj [
  ("n",toJson q.n),("matrix",toJson (q.rows.map (fun r => List.ofFn r.coefficient))),
  ("rhs",toJson (q.rows.map BinaryILP.Row.rhs)),("bits",toJson [q.coefficientBits,q.rhsBits])]

def bits (n value : Nat) : Fin n → Bool := fun i => value.testBit i.val

def code {n : Nat} (w : Fin n → Bool) : Nat :=
  ((List.finRange n).map (fun i => if w i then 2^i.val else 0)).sum

def accepted (p : Guarded) (w : Fin p.base.n → Bool) : Decidable (guardedProblem.valid p w) := by
  change Decidable (CutBridge.accepts p.base w)
  unfold CutBridge.accepts firstFalse
  infer_instance

def targetAccepted (q : BinaryILP.Instance) (w : Fin q.n → Bool) : Decidable (BinaryILP.accepts q w) := by
  unfold BinaryILP.accepts
  infer_instance

def forward (p : Guarded) : List (List Nat) :=
  (List.range (2^p.base.n)).flatMap (fun i =>
    let word := bits p.base.n i
    letI := accepted p word
    if h : guardedProblem.valid p word then
      (List.finRange (CutDivision.reduction.factor p)).map
        (fun tag =>
          let s : Solutions guardedProblem p := ⟨word,h⟩
          let equiv := CutDivision.reduction.witnesses p
          let z := equiv.decode (s,tag)
          let back := equiv.encode z
          [i,tag.val,code z.val,code back.1.val,back.2.val])
    else [])

def backward (p : Guarded) : List (List Nat) :=
  let q := CutDivision.reduction.map p
  let equiv := CutDivision.reduction.witnesses p
  (List.range (2^q.n)).filterMap (fun i =>
    let word := bits q.n i
    letI := targetAccepted q word
    if h : BinaryILP.accepts q word then
      let z : Solutions BinaryILP.problem q := ⟨word,h⟩
      let s := equiv.encode z
      some [i,code s.1.val,s.2.val,code (equiv.decode s).val]
    else none)

def probe (r : Request) : Except String Json := do
  let src ← readSource r
  if distinct : (OddCliqueGuard.pairs src).Nodup then
    if admitted : OddCliqueGuard.guard src=true then
      let p : Guarded := ⟨src,distinct,admitted⟩
      let q := CutDivision.reduction.map p
      let reverse := if q.n≤15 then toJson (backward p) else Json.null
      return Json.mkObj [("accepted",toJson true),("factor",toJson (CutDivision.reduction.factor p)),
        ("target",ilpData q),("forward",toJson (forward p)),("backward",reverse)]
    else return Json.mkObj [("accepted",toJson false)]
  else .error "duplicate edge in normalized source"

end NPFormal.OddCliqueFixtures

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected one JSON input file")
  let raw ← IO.FS.readFile file
  let profiles ← IO.ofExcept (Json.parse raw >>= fromJson? (α:=List NPFormal.OddCliqueFixtures.Request))
  for profile in profiles do
    let result ← IO.ofExcept (NPFormal.OddCliqueFixtures.probe profile)
    IO.println result.compress
