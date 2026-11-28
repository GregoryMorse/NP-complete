import NPFormal.OR4Occurrence
import NPFormal.OR4Witnesses
import NPFormal.BitCodes
import Lean.Data.Json
open NPFormal NPFormal.GadgetSubstitution Lean

def literal {n h : Nat} (i : Fin (n+h)) (b : Bool) : Signed (Sum (Fin n) (Fin h)) :=
  ⟨if hi : i.val<n then .inl ⟨i.val,hi⟩ else .inr ⟨i.val-n,by have := i.isLt; omega⟩,b⟩

def codeLiteral {n h : Nat} (l : Signed (Sum (Fin n) (Fin h))) : Int :=
  let i := match l.var with | .inl i => i.val+1 | .inr i => n+i.val+1
  if l.positive then Int.ofNat i else -Int.ofNat i

def codeRows {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) : List (List Int) :=
  rows.map (List.map codeLiteral)

def library (n h : Nat) : Formula (Sum (Fin n) (Fin h)) :=
  (List.range (3^(n+h))).map (fun mask => (List.finRange (n+h)).filterMap (fun i =>
    match mask / 3^i.val % 3 with
    | 0 => none | 1 => some (literal i true) | _ => some (literal i false)))

def subset {A : Type} (xs : List A) (mask : Nat) : List A :=
  (List.finRange xs.length).filterMap (fun i => if mask.testBit i.val then some xs[i] else none)

def bits (n u : Nat) : Fin n → Bool := fun i => u.testBit i.val

def emitUnit (family : String) (n h id : Nat) (base : Formula (Sum (Fin n) (Fin h))) (v : Fin h) (b : Bool) : IO Unit := do
  let rows := [⟨Sum.inr v,b⟩]::base
  let target := UnitElimination.residual (Sum.inr v) b rows
  let mut fibers := []
  for xcode in List.range (2^n) do
    let x := bits n xcode
    let eq := PrivateUnit.fiberEquiv rows v b (by simp [rows]) x
    let mut values := []
    for ycode in List.range (2^h) do
      let y := bits h ycode
      let original := evaluate .cnf rows (Sum.elim x y)
      let accepted := evaluate .cnf target (Sum.elim x y)
      let mut fields := [("y",toJson ycode),("source",toJson original),("accepted",toJson accepted)]
      if valid : accepted=true then
        let tagged := eq.encode ⟨y,valid⟩
        let back := eq.decode tagged
        fields := fields++[("image",toJson (BitCodes.encode h tagged.1.val)),("tag",toJson tagged.2),
          ("back",toJson (BitCodes.encode h back.val))]
      values := values++[Json.mkObj fields]
    fibers := fibers++[Json.mkObj [("x",toJson xcode),("source_count",toJson (PrivateUnit.fiberCount rows x)),
      ("target_count",toJson (PrivateUnit.fiberCount target x)),("values",Json.arr values.toArray)]]
  IO.println (Json.mkObj [("kind",toJson "private-unit"),("family",toJson family),("n",toJson n),("h",toJson h),
    ("id",toJson id),("v",toJson v.val),("b",toJson b),("rows",toJson (codeRows rows)),
    ("removed_clauses",toJson (UnitElimination.discardedClauses (Sum.inr v) b rows)),
    ("removed_occurrences",toJson (UnitElimination.discardedOccurrences (Sum.inr v) b rows)),
    ("target_width",toJson ((target.map List.length).foldr Nat.max 0)),
    ("predicted_width",toJson ((rows.map (fun row => if UnitElimination.satisfied (Sum.inr v) b row then 0
      else (UnitElimination.trim (Sum.inr v) row).length)).foldr Nat.max 0)),
    ("target",toJson (codeRows target)),("fibers",Json.arr fibers.toArray)]).compress

def modelCode {h : Nat} (w : (Fin 4 → Bool) × (Fin h → Bool)) : Nat :=
  BitCodes.encode 4 w.1+16*BitCodes.encode h w.2

def main : IO Unit := do
  for n in List.range 3 do
    for h in List.range 3 do
      if n+h≤2 then
        let all := library n h
        for id in List.range (2^all.length) do
          for v in List.finRange h do
            for b in [false,true] do emitUnit "small" n h id (subset all id) v b
  for h in [2,4] do
    if two : 2≤h then
      let embedded : Formula (Sum (Fin 4) (Fin h)) := substitute (fun v => match v with
        | .inl i => ⟨Sum.inl i,true⟩ | .inr i => ⟨Sum.inr ⟨i.val,by have := i.isLt; omega⟩,true⟩) OR4Bounds.exactRows
      for b in [false,true] do emitUnit "uniform" 4 h 0 embedded ⟨1,by omega⟩ b
  let raw : Formula (Sum (Fin 2) (Fin 2)) := [[literal 2 false,literal 0 true],
    [literal 1 true,literal 3 true,literal 3 true],[literal 3 true,literal 3 false]]
  emitUnit "raw" 2 2 0 raw 0 true
  emitUnit "raw-contradiction" 2 2 0 ([⟨Sum.inr 0,false⟩]::raw) 0 true
  emitUnit "zero-factor" 4 1 0 [[⟨Sum.inr 0,false⟩]] 0 true
  for u in List.range 16 do
    let a := bits 4 u
    let mut fields := [("kind",toJson "source"),("u",toJson u),("accepted",toJson (OR4Bounds.source a))]
    if valid : OR4Bounds.source a=true then
      let source : OR4Witnesses.Source := ⟨a,valid⟩
      let encoded := OR4Witnesses.exactWitnesses.encode source
      let back := OR4Witnesses.exactWitnesses.decode encoded
      let tagged := [false,true].map (fun tag =>
        let w := OR4Witnesses.strictWitnesses.decode (source,tag)
        let back := OR4Witnesses.strictWitnesses.encode w
        Json.mkObj [("tag",toJson tag),("target",toJson (modelCode w.val)),
          ("back_source",toJson (BitCodes.encode 4 back.1.val)),("back_tag",toJson back.2)])
      fields := fields++[("exact",toJson (modelCode encoded.val)),("back",toJson (BitCodes.encode 4 back.val)),
        ("strict",toJson tagged)]
    IO.println (Json.mkObj fields).compress
  for u in List.range 32 do
    let a := bits 4 u
    let y := bits 1 (u/16)
    let accepted := evaluate .cnf OR4Bounds.exactRows (Sum.elim a y)
    let mut fields := [("kind",toJson "exact"),("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let w : OR4Witnesses.Model 1 OR4Bounds.exactRows := ⟨(a,y),valid⟩
      let source := OR4Witnesses.exactWitnesses.decode w
      let back := OR4Witnesses.exactWitnesses.encode source
      fields := fields++[("source",toJson (BitCodes.encode 4 source.val)),("back",toJson (modelCode back.val))]
    IO.println (Json.mkObj fields).compress
  for u in List.range 64 do
    let a := bits 4 u
    let y := bits 2 (u/16)
    let accepted := evaluate .cnf OR4Bounds.strictRows (Sum.elim a y)
    let mut fields := [("kind",toJson "strict"),("u",toJson u),("accepted",toJson accepted)]
    if valid : accepted=true then
      let w : OR4Witnesses.Model 2 OR4Bounds.strictRows := ⟨(a,y),valid⟩
      let pair := OR4Witnesses.strictWitnesses.encode w
      let back := OR4Witnesses.strictWitnesses.decode pair
      fields := fields++[("source",toJson (BitCodes.encode 4 pair.1.val)),("tag",toJson pair.2),
        ("back",toJson (modelCode back.val))]
    IO.println (Json.mkObj fields).compress
  let onePort : Formula (Sum (Fin 1) (Fin 0)) := [[⟨Sum.inl 0,true⟩]]
  IO.println (Json.mkObj [("kind",toJson "single-port"),
    ("values",toJson ((List.range 2).map (fun u => evaluate .cnf onePort (Sum.elim (bits 1 u) Fin.elim0))))]).compress
  let noUnit : Formula (Sum (Fin 0) (Fin 2)) := [[literal 0 true,literal 1 true]]
  let residual := UnitElimination.residual (Sum.inr 0) true noUnit
  let worlds := (List.range 4).map (bits 2)
  IO.println (Json.mkObj [("kind",toJson "missing-unit"),
    ("unit_present",toJson (noUnit.any (fun row => row.length==1))),
    ("source",toJson (worlds.map (fun y => evaluate .cnf noUnit (Sum.elim Fin.elim0 y)))),
    ("target",toJson (worlds.map (fun y => evaluate .cnf residual (Sum.elim Fin.elim0 y))))]).compress
