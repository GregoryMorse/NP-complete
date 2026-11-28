import NPFormal.OR4CoreBounds
import NPFormal.FiniteCores
import NPFormal.CoreCapacity
import Lean.Data.Json
open NPFormal NPFormal.GadgetSubstitution NPFormal.RetainedCores Lean

def lit {n h : Nat} (i : Fin (n+h)) (b : Bool) : Signed (Sum (Fin n) (Fin h)) :=
  ⟨if hi : i.val<n then .inl ⟨i.val,hi⟩ else .inr ⟨i.val-n,by have := i.isLt; omega⟩,b⟩

def literalCode {n h : Nat} (l : Signed (Sum (Fin n) (Fin h))) : Int :=
  let i := match l.var with | .inl i => i.val+1 | .inr i => n+i.val+1
  if l.positive then Int.ofNat i else -Int.ofNat i

def rowsCode {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) : List (List Int) :=
  rows.map (List.map literalCode)

def word {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | k+1 => alphabet.flatMap (fun a => (word alphabet k).map (a :: ·))

def library (n h : Nat) : Formula (Sum (Fin n) (Fin h)) :=
  (List.range (3^(n+h))).map (fun mask => (List.finRange (n+h)).filterMap (fun i =>
    match mask / 3^i.val % 3 with
    | 0 => none | 1 => some (lit i true) | _ => some (lit i false)))

def subset {A : Type} (xs : List A) (mask : Nat) : List A :=
  (List.finRange xs.length).filterMap (fun i => if mask.testBit i.val then some xs[i] else none)

def fullValues {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) : List Bool :=
  (List.range (2^(n+h))).map (fun u => evaluate .cnf rows
    (Sum.elim (fun i => u.testBit i.val) (fun i => u.testBit (n+i.val))))

def zeroHot {n h : Nat} (rows : Formula (Sum (Fin n) (Fin h))) : Bool :=
  FiniteCores.bad zeroHolds (CanonicalColumns.columns h).values rows &&
    (List.finRange n).all (fun j => (CanonicalColumns.columns h).values.any
      (fun y => MinimalCores.accepts (hotHolds j) rows y))

def emitCNF (family : String) (n h id : Nat) (rows : Formula (Sum (Fin n) (Fin h))) : IO Unit := do
  let core := finiteCore rows
  IO.println (Json.mkObj [("kind",toJson "cnf"),("family",toJson family),("n",toJson n),
    ("h",toJson h),("id",toJson id),("rows",toJson (rowsCode rows)),("core",toJson (rowsCode core)),
    ("bad",toJson (FiniteCores.bad zeroHolds (CanonicalColumns.columns h).values rows)),
    ("minimal",toJson (FiniteCores.check zeroHolds (CanonicalColumns.columns h).values core)),
    ("zero_hot",toJson (zeroHot rows)),("core_zero_hot",toJson (zeroHot core)),
    ("helpers",toJson (helperCount core)),("values",toJson (fullValues rows)),
    ("core_values",toJson (fullValues core))]).compress

def emitGeneric (w dup : Nat) (rows : List Nat) : IO Unit := do
  let all := List.finRange w
  let worlds := if dup==0 then all else all++all
  let holds := fun (mask : Nat) (i : Fin w) => mask.testBit i.val
  let core := FiniteCores.minimize holds worlds rows
  let joint := if hw : 0<w then
    CoreCapacity.represented holds worlds core ⟨0,hw⟩ ⟨w-1,by omega⟩ else false
  let rowwise := if hw : 0<w then worlds.all (fun u => core.all (fun mask =>
    (holds mask u == holds mask ⟨0,hw⟩) || (holds mask u == holds mask ⟨w-1,by omega⟩))) else false
  IO.println (Json.mkObj [("kind",toJson "generic"),("w",toJson w),("duplicate_worlds",toJson dup),
    ("rows",toJson rows),("core",toJson core),("bad",toJson (FiniteCores.bad holds worlds rows)),
    ("minimal",toJson (FiniteCores.check holds worlds core)),
    ("joint_representatives",toJson joint),("rowwise_representatives",toJson rowwise),
    ("values",toJson (all.map (MinimalCores.accepts holds rows))),
    ("core_values",toJson (all.map (MinimalCores.accepts holds core)))]).compress

def attach (helper : Formula (Sum (Fin 0) (Fin 2))) : List (Formula (Sum (Fin 4) (Fin 2))) :=
  helper.foldr (fun row tails =>
    ((List.range 16).filter (fun mask => (List.finRange 4).countP (fun i => mask.testBit i.val)+row.length≤3)).flatMap
      (fun mask => tails.map (fun tail =>
        ((List.finRange 4).filterMap (fun i => if mask.testBit i.val then some ⟨Sum.inl i,true⟩ else none) ++
          row.map (fun l => ⟨Sum.inr (match l.var with | .inl i => Fin.elim0 i | .inr v => v),l.positive⟩)) :: tail))) [[]]

def main : IO Unit := do
  for w in List.range 6 do
    for p in List.range (2^w) do
      for q in List.range (2^w) do
        let worlds := List.finRange w
        let small := fun i : Fin w => p.testBit i.val
        let large := fun i : Fin w => q.testBit i.val
        IO.println (Json.mkObj [("kind",toJson "nested"),("w",toJson w),("p",toJson p),("q",toJson q),
          ("small",toJson (worlds.filter small |>.map Fin.val)),("large",toJson (worlds.filter large |>.map Fin.val)),
          ("contained",toJson (worlds.all (fun i => !small i || large i))),
          ("same",toJson ((worlds.filter small).length==(worlds.filter large).length))]).compress
  for w in List.range 4 do
    for length in List.range 4 do
      for rows in word (List.range (2^w)) length do
        for dup in [0,1] do emitGeneric w dup rows
  for dup in [0,1] do emitGeneric 4 dup [10,12,7]
  for n in List.range 3 do
    for h in List.range 3 do
      if n+h≤2 then
        let all := library n h
        for id in List.range (2^all.length) do emitCNF "small" n h id (subset all id)
  for h in List.range 3 do
    let alphabet := (List.finRange (4+h)).flatMap (fun i => [lit i true,lit i false])
    let mut id := 0
    for length in List.range 4 do
      for row in word alphabet length do
        emitCNF "raw" 4 h id [row]
        id := id+1
  let helpers := library 0 2
  let mut id2 := 0
  let mut id3 := 0
  let mut id4 := 0
  for a in List.finRange helpers.length do
    for b in List.finRange helpers.length do
      if a.val<b.val then
        let pair := [helpers[a],helpers[b]]
        if FiniteCores.check zeroHolds (CanonicalColumns.columns 2).values pair then
          for rows in attach pair do
            if (List.finRange 4).all (fun j => rows.flatten.any (fun l => decide (l.var=Sum.inl j))) then
              emitCNF "core2" 4 2 id2 rows
              id2 := id2+1
        for c in List.finRange helpers.length do
          if b.val<c.val then
            let triple := [helpers[a],helpers[b],helpers[c]]
            if FiniteCores.check zeroHolds (CanonicalColumns.columns 2).values triple then
              for rows in attach triple do
                if (List.finRange 4).all (fun j => rows.flatten.any (fun l => decide (l.var=Sum.inl j))) then
                  emitCNF "core3" 4 2 id3 rows
                  id3 := id3+1
            for d in List.finRange helpers.length do
              if c.val<d.val then
                let quad := triple++[helpers[d]]
                if FiniteCores.check zeroHolds (CanonicalColumns.columns 2).values quad then
                  for rows in attach quad do
                    if (List.finRange 4).all (fun j => rows.flatten.any (fun l => decide (l.var=Sum.inl j))) then
                      emitCNF "core4" 4 2 id4 rows
                      id4 := id4+1
  emitCNF "decision" 4 1 0 OR4Bounds.decisionRows
  emitCNF "exact" 4 1 0 OR4Bounds.exactRows
  emitCNF "strict" 4 2 0 OR4Bounds.strictRows
  let embedded := substitute (fun v => match v with
    | .inl i => ⟨Sum.inl i,true⟩ | .inr i => ⟨Sum.inr (⟨i.val,by have := i.isLt; omega⟩ : Fin 4),true⟩)
    OR4Bounds.decisionRows
  emitCNF "decision-free" 4 4 0 embedded
  let pair : Formula (Sum (Fin 4) (Fin 4)) := [
    [lit 0 true,lit 1 true,lit 4 true],[lit 2 true,lit 3 true,lit 4 false]]
  let extras := (library 4 4).filter (fun row => row.length≤3)
  for id in List.finRange extras.length do emitCNF "pair-extra" 4 4 id.val (pair++[extras[id]])
  emitCNF "width-equality" 4 0 0 [[lit 0 true,lit 1 true,lit 2 true,lit 3 true]]
  let raw : Formula (Sum (Fin 4) (Fin 2)) := [
    [lit 0 true,lit 0 false],[lit 0 true,lit 0 true,lit 4 true],
    [lit 1 true,lit 2 true,lit 4 false],[lit 3 true,lit 5 true], [lit 5 false]]
  emitCNF "raw-multi" 4 2 0 raw
  let emptyWorlds : List (Fin 1) := []
  IO.println (Json.mkObj [("kind",toJson "incomplete-worlds"),
    ("checked",toJson (FiniteCores.check (fun (_ : Nat) (_ : Fin 1) => true) emptyWorlds [])),
    ("actual_sat",toJson (!FiniteCores.bad (fun (_ : Nat) (_ : Fin 1) => true) (List.finRange 1) []))]).compress
  let pure : Formula (Sum (Fin 0) (Fin 2)) := [[lit 0 true,lit 1 true]]
  let residual := pure.filter (fun row => !uses row 0)
  let ws := (CanonicalColumns.columns 2).values
  let image := ws.map (fun y => UnitElimination.overwrite y 0 true)
  IO.println (Json.mkObj [("kind",toJson "pure-count"),("source_count",toJson ((ws.filter
      (MinimalCores.accepts zeroHolds pure)).length)),("residual_count",toJson ((ws.filter
      (MinimalCores.accepts zeroHolds residual)).length)),("updated_valid",toJson (image.all
      (MinimalCores.accepts zeroHolds pure))),
    ("image_codes",toJson (image.map (fun y => (if y 0 then 1 else 0)+(if y 1 then 2 else 0))))]).compress
