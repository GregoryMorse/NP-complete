import NPFormal.OR4Compiler
import NPFormal.OR4Witnesses
import NPFormal.BitCodes
import Lean.Data.Json
open NPFormal NPFormal.GadgetSubstitution Lean

def bits (n u : Nat) : Fin n → Bool := fun i => u.testBit i.val

def codeLiteral {n h : Nat} (l : Signed (Sum (Fin n) (Fin h))) : Int :=
  let i := match l.var with | .inl v => v.val+1 | .inr v => n+v.val+1
  if l.positive then Int.ofNat i else -Int.ofNat i

def codeFinLiteral {n : Nat} (l : Signed (Fin n)) : Int :=
  if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)

def rawRows (n h family : Nat) : Formula (Sum (Fin n) (Fin h)) :=
  let lits := (List.finRange (n+h)).map (fun i =>
    (⟨if hi : i.val<n then .inl ⟨i.val,hi⟩ else .inr ⟨i.val-n,by have := i.isLt; omega⟩,
      i.val%2==0⟩ : Signed (Sum (Fin n) (Fin h))))
  match family with
  | 0 => []
  | 1 => [[]]
  | 2 => [lits,lits.reverse]
  | _ => [lits++lits,lits.map Signed.neg]

def emitLayout (family : String) (n m id : Nat) (h : Fin m → Nat)
    (rows : (i : Fin m) → Formula (Sum (Fin n) (Fin (h i)))) : IO Unit := do
  let total := n+PrivateBlocks.sum m h
  let target := PrivateLayout.emit n m h rows
  let coords := (List.finRange m).map (fun i =>
    (List.finRange (h i)).map (fun j => n+(PrivateLayout.privateIndex m h i j).val))
  let mut values := []
  for u in List.range (2^total) do
    let x := bits n u
    let ys i := bits (h i) (u / 2^(n+(((List.finRange m).take i.val).map h).sum))
    let image := (PrivateLayout.assignment n m h).encode (x,ys)
    let back := (PrivateLayout.assignment n m h).decode image
    let decoded := (PrivateLayout.assignment n m h).decode (bits total u)
    let restored := (PrivateLayout.assignment n m h).encode decoded
    let accepted := evaluate .cnf target (bits total u)
    let mut fields := [("u",toJson u),("image",toJson (BitCodes.encode total image)),
      ("back_x",toJson (BitCodes.encode n back.1)),
      ("back_helpers",toJson ((List.finRange m).map (fun i => BitCodes.encode (h i) (back.2 i)))),
      ("decoded_x",toJson (BitCodes.encode n decoded.1)),
      ("decoded_helpers",toJson ((List.finRange m).map (fun i => BitCodes.encode (h i) (decoded.2 i)))),
      ("restored",toJson (BitCodes.encode total restored)),("accepted",toJson accepted),
      ("image_accepted",toJson (evaluate .cnf target image)),
      ("blocks",toJson ((List.finRange m).map (fun i => evaluate .cnf (rows i) (Sum.elim x (ys i))))),
      ("decoded_blocks",toJson ((List.finRange m).map (fun i => evaluate .cnf (rows i) (Sum.elim decoded.1 (decoded.2 i)))))]
    if valid : accepted=true then
      let e := PrivateLayout.modelsEquiv n m h rows
      let w := e.encode ⟨bits total u,valid⟩
      fields := fields++[("model_x",toJson (BitCodes.encode n w.val.1)),
        ("model_helpers",toJson ((List.finRange m).map (fun i => BitCodes.encode (h i) (w.val.2 i)))),
        ("model_back",toJson (BitCodes.encode total (e.decode w).val))]
    values := values++[Json.mkObj fields]
  IO.println (Json.mkObj [("kind",toJson "layout"),("family",toJson family),("n",toJson n),
    ("m",toJson m),("id",toJson id),("h",toJson ((List.finRange m).map h)),
    ("rows",toJson ((List.finRange m).map (fun i => (rows i).map (List.map codeLiteral)))),
    ("target",toJson (target.map (List.map codeFinLiteral))),("coordinates",toJson coords),
    ("clauses",toJson target.length),("occurrences",toJson ((target.map List.length).sum)),
    ("values",Json.arr values.toArray)]).compress

def codeUpstream (rows : Complexity.SAT.CNF) : List (List Int) := rows.map (List.map (fun l =>
  if l.positive then Int.ofNat (l.var+1) else -Int.ofNat (l.var+1)))

def emitCompiler (label : String) (f : NPFormal.CNF) : IO Unit := do
  let target := FlatCompiler.output f
  let mut sources := []
  for u in List.range (2^f.n) do
    let a := bits f.n u
    let accepted := Complexity.SAT.evalCNF (PalomarBridge.extend a) (PalomarBridge.formula f)
    let mut fields := [("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let e := FiniteModels.compilerEquiv f
      let w := e.encode ⟨a,valid⟩
      fields := fields++[("image",toJson (BitCodes.encode target.1 w.val)),
        ("back",toJson (BitCodes.encode f.n (e.decode w).val)),
        ("tagged",toJson ([false,true].map (fun tag =>
          BitCodes.encode (target.1+1) ((OR4Compiler.strictWitnesses f).decode (⟨a,valid⟩,tag)).val)))]
    sources := sources++[Json.mkObj fields]
  let mut exact := []
  for u in List.range (2^target.1) do
    let a := bits target.1 u
    let accepted := Complexity.SAT.evalCNF (PalomarBridge.extend a) target.2
    let mut fields := [("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let e := FiniteModels.compilerEquiv f
      let w := e.decode ⟨a,valid⟩
      fields := fields++[("source",toJson (BitCodes.encode f.n w.val)),
        ("back",toJson (BitCodes.encode target.1 (e.encode w).val))]
    exact := exact++[Json.mkObj fields]
  let mut strict := []
  for u in List.range (2^(target.1+1)) do
    let a := bits (target.1+1) u
    let accepted := Complexity.SAT.evalCNF (PalomarBridge.extend a) target.2
    let mut fields := [("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let e := OR4Compiler.strictWitnesses f
      let w := e.encode ⟨a,valid⟩
      fields := fields++[("source",toJson (BitCodes.encode f.n w.1.val)),("tag",toJson w.2),
        ("back",toJson (BitCodes.encode (target.1+1) (e.decode w).val))]
    strict := strict++[Json.mkObj fields]
  IO.println (Json.mkObj [("kind",toJson "compiler"),("label",toJson label),("n",toJson f.n),
    ("source",toJson (codeUpstream (PalomarBridge.formula f))),("target_n",toJson target.1),
    ("target",toJson (codeUpstream target.2)),("sources",Json.arr sources.toArray),
    ("exact",Json.arr exact.toArray),("strict",Json.arr strict.toArray)]).compress

def main : IO Unit := do
  for n in List.range 3 do
    for m in List.range 4 do
      for mask in List.range (3^m) do
        let h := fun i : Fin m => mask / 3^i.val % 3
        if PrivateBlocks.sum m h≤4 then
          for family in List.range 4 do
            emitLayout "raw" n m (4*mask+family) h (fun i => rawRows n (h i) family)
  for m in [1,2,3] do
    emitLayout "or4-decision" 4 m 0 (fun _ => 1) (fun _ => OR4Bounds.decisionRows)
    emitLayout "or4-exact" 4 m 0 (fun _ => 1) (fun _ => OR4Bounds.exactRows)
    emitLayout "or4-local-division" 4 m 0 (fun _ => 2) (fun _ => OR4Bounds.strictRows)
  emitCompiler "empty" ⟨0,[]⟩
  emitCompiler "unused" ⟨3,[]⟩
  emitCompiler "positive-unit" ⟨1,[[⟨0,true⟩,⟨0,true⟩,⟨0,true⟩,⟨0,true⟩]]⟩
  emitCompiler "tautology" ⟨1,[[⟨0,true⟩,⟨0,false⟩,⟨0,true⟩,⟨0,false⟩]]⟩
  emitCompiler "contradiction" ⟨1,[[⟨0,true⟩,⟨0,true⟩,⟨0,true⟩,⟨0,true⟩],
    [⟨0,false⟩,⟨0,false⟩,⟨0,false⟩,⟨0,false⟩]]⟩
  emitCompiler "or4" ⟨4,[[⟨0,true⟩,⟨1,true⟩,⟨2,true⟩,⟨3,true⟩]]⟩
  emitCompiler "signed-pair" ⟨4,[[⟨0,true⟩,⟨1,true⟩,⟨2,true⟩,⟨3,true⟩],
    [⟨0,false⟩,⟨1,true⟩,⟨2,false⟩,⟨3,true⟩]]⟩
  emitCompiler "all-binary-clauses" ⟨2,[[⟨0,true⟩,⟨0,true⟩,⟨1,true⟩,⟨1,true⟩],
    [⟨0,false⟩,⟨0,false⟩,⟨1,true⟩,⟨1,true⟩],
    [⟨0,true⟩,⟨0,true⟩,⟨1,false⟩,⟨1,false⟩],
    [⟨0,false⟩,⟨0,false⟩,⟨1,false⟩,⟨1,false⟩]]⟩
