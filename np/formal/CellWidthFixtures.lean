import Lean.Data.Json
import NPFormal.CellWidthCodecs
import NPFormal.Testing.WitnessFixtures
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

open Lean NPFormal GadgetSubstitution MajorityClosure Testing.WitnessFixtures

def cwName : CellWidths.Kind → String
  | .half => "half" | .full => "full" | .conj => "and" | .disj => "or" | .xor => "xor"

def cwTruth : (kind : CellWidths.Kind) → (Fin (CellWidths.boundary kind) → Bool) → Bool
  | .half,w => decide (MajorityClosure.halfAdder w)
  | .full,w => decide (MajorityClosure.fullAdder w)
  | .conj,w => decide (MajorityClosure.andGate w)
  | .disj,w => decide (MajorityClosure.orGate w)
  | .xor,w => decide (MajorityClosure.xorGate w)

theorem cwTruth_iff (kind : CellWidths.Kind) (w : Fin (CellWidths.boundary kind) → Bool) :
    cwTruth kind w=true ↔ CellWidths.relation kind w := by
  cases kind <;> simp [cwTruth,CellWidths.relation]

def cwSigned {n : Nat} (l : Signed (Fin n)) : Int :=
  if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)

def cwSources (kind : CellWidths.Kind) : List {w : Fin (CellWidths.boundary kind) → Bool // CellWidths.relation kind w} :=
  (List.range (2^CellWidths.boundary kind)).filterMap (fun u =>
    let w := Testing.WitnessFixtures.bits (CellWidths.boundary kind) u
    if good : cwTruth kind w=true then some ⟨w,(cwTruth_iff kind w).mp good⟩ else none)

def cwDescription {b : Nat} (source : Fin b → Bool) (tag : Option Bool) : Json :=
  Json.mkObj [("bits",toJson (values source)),("tag",toJson tag)]

def cwForward {n : Nat} (kind : CellWidths.Kind) (formula : Formula (Fin n))
    (ports : Fin (CellWidths.boundary kind) → Fin n) : Array Json :=
  ((List.range (2^CellWidths.boundary kind)).map (fun u =>
    Json.mkObj [("u",toJson u),("accepted",toJson (cwTruth kind (Testing.WitnessFixtures.bits (CellWidths.boundary kind) u))),
      ("fiber",toJson (fiberCount formula ports (Testing.WitnessFixtures.bits (CellWidths.boundary kind) u)))])).toArray

def cwMetadata {n : Nat} (kind : CellWidths.Kind) (layout : String) (division : Bool)
    (formula : Formula (Fin n)) (ports : Fin (CellWidths.boundary kind) → Fin n) : List (String × Json) :=
  [("record",toJson "cell"),("kind",toJson (cwName kind)),("layout",toJson layout),("division",toJson division),
    ("factor",toJson (if division then 2 else 1 : Nat)),("boundary_n",toJson (CellWidths.boundary kind)),
    ("target_n",toJson n),("clauses",toJson (formula.map (List.map cwSigned))),
    ("ports",toJson ((List.finRange (CellWidths.boundary kind)).map (fun i => (ports i).val))),
    ("M",toJson formula.length),("L",toJson ((formula.map List.length).sum)),
    ("K",toJson (ClauseCosts.width formula))]

def cwEmitCell {n : Nat} (kind : CellWidths.Kind) (layout : String) (formula : Formula (Fin n))
    (ports : Fin (CellWidths.boundary kind) → Fin n)
    (raw : WitnessEquiv {w : Fin (CellWidths.boundary kind) → Bool // CellWidths.relation kind w}
      {w : Fin n → Bool // evaluate .cnf formula w=true}) (division : Bool) : IO Unit := do
  if division then
    let padded := CNFFreeBit.rows formula
    let f := FiniteCNF.formula (n+1) padded
    let e := FunctionalBlocks.taggedWitnesses formula raw
    let sources := (cwSources kind).flatMap (fun w => [(w,false),(w,true)])
    let data := fun source => Vector.ofFn (e.encode source).val
    Testing.WitnessFixtures.emit (cwMetadata kind layout true padded (CountedFibers.padRetain ports)) f e sources
      (fun source => cwDescription source.1.val (some source.2)) data
      (fun _ => MemoizedPrograms.assignment_ofFn _)
      (cwForward kind padded (CountedFibers.padRetain ports)) (List.range (2^f.n))
  else
    let f := FiniteCNF.formula n formula
    let e := raw.trans (FiniteCNF.formulaWitnesses n formula)
    let data := fun source => Vector.ofFn (e.encode source).val
    Testing.WitnessFixtures.emit (cwMetadata kind layout false formula ports) f e (cwSources kind)
      (fun source => cwDescription source.val none) data (fun _ => MemoizedPrograms.assignment_ofFn _)
      (cwForward kind formula ports) (List.range (2^f.n))

def cwCounter (kind : CellWidths.Kind) (triple : List Nat) : IO Unit := do
  let b := CellWidths.boundary kind
  let merged := combine (Testing.WitnessFixtures.bits b (triple.getD 0 0)) (Testing.WitnessFixtures.bits b (triple.getD 1 0)) (Testing.WitnessFixtures.bits b (triple.getD 2 0))
  IO.println (Json.mkObj [("record",toJson "counter"),("name",toJson (cwName kind)),("n",toJson b),
    ("truth",toJson ((List.range (2^b)).map (fun u => cwTruth kind (Testing.WitnessFixtures.bits b u)))),
    ("triple",toJson triple),("majority",toJson (code merged)),("accepted",toJson (cwTruth kind merged))]).compress

def cwClause (n identifier : Nat) : List (Signed (Fin n)) :=
  (List.finRange n).filterMap (fun i =>
    let digit := identifier/3^i.val%3
    if digit==0 then none else some ⟨i,digit==1⟩)

def cwFormula (n mask : Nat) : Formula (Fin n) :=
  (List.range (3^n)).filterMap (fun j => if mask.testBit j then some (cwClause n j) else none)

structure CWPorts (n : Nat) where
  name : String
  b : Nat
  ports : Fin b → Fin n

def cwPorts (n : Nat) : List (CWPorts n) :=
  [⟨"none",0,Fin.elim0⟩,⟨"identity",n,id⟩]++
    if positive : 0<n then [⟨"first",2,fun _ => ⟨0,positive⟩⟩] else []

def cwReverse (n : Nat) : WitnessEquiv (Fin n) (Fin n) where
  encode := Fin.rev
  decode := Fin.rev
  decode_encode := Fin.rev_rev
  encode_decode := Fin.rev_rev

def cwTransport {b n N : Nat} {A : (Fin b → Bool) → Type}
    (metadata : List (String × Json)) (original : Formula (Fin n)) (oldPorts : Fin b → Fin n)
    (formula : Formula (Fin N)) (ports : Fin b → Fin N)
    (equivs : ∀ source, WitnessEquiv (A source) (CountedFibers.Models formula ports source))
    (sources : ∀ source,List (A source)) (describe : ∀ source,A source → Json) : IO Unit := do
  let mut fibers : Array Json := #[]
  let mut sourceRows : Array Json := #[]
  for u in List.range (2^b) do
    let boundary := Testing.WitnessFixtures.bits b u
    fibers := fibers.push (Json.mkObj [("u",toJson u),
      ("original",toJson (fiberCount original oldPorts boundary)),("target",toJson (fiberCount formula ports boundary))])
    for source in sources boundary do
      let image := (equivs boundary).encode source
      sourceRows := sourceRows.push (Json.mkObj [("boundary",toJson u),("source",describe boundary source),
        ("image",toJson (code image.val)),("source_back",describe boundary ((equivs boundary).decode image))])
  let mut targetRows : Array Json := #[]
  for u in List.range (2^N) do
    let w := Testing.WitnessFixtures.bits N u
    let boundary := project ports w
    let mut fields := [("u",toJson u),("accepted",toJson (evaluate .cnf formula w)),("boundary",toJson (code boundary))]
    if good : evaluate .cnf formula w=true then
      let target : CountedFibers.Models formula ports boundary :=
        ⟨w,(CountedFibers.predicate_iff _ _ _ _).mpr ⟨good,rfl⟩⟩
      let source := (equivs boundary).decode target
      fields := fields++[("decoded",describe boundary source),("target_back",toJson (code ((equivs boundary).encode source).val))]
    targetRows := targetRows.push (Json.mkObj fields)
  IO.println (Json.mkObj (metadata++[("target_n",toJson N),("clauses",toJson (formula.map (List.map cwSigned))),
    ("ports",toJson ((List.finRange b).map (fun i => (ports i).val))),
    ("forward",toJson ((List.range (2^n)).map (fun u => Json.mkObj [("u",toJson u),("accepted",toJson (evaluate .cnf original (Testing.WitnessFixtures.bits n u)))]))),
    ("fibers",Json.arr fibers),("sources",Json.arr sourceRows),("targets",Json.arr targetRows)])).compress

def cwEmitTransport (n mask : Nat) (p : CWPorts n) (reverse division : Bool) : IO Unit := do
  let original := cwFormula n mask
  let permutation := if reverse then cwReverse n else WitnessEquiv.refl (Fin n)
  let renamed := FiniteCNF.reindex permutation original
  let ports := CountedFibers.reindexRetain permutation p.ports
  let e := fun boundary => CountedFibers.reindexedWitnesses permutation original p.ports boundary
  let metadata := [("record",toJson "transport"),("original_n",toJson n),("mask",toJson mask),
    ("mode",toJson p.name),("boundary_n",toJson p.b),("reverse",toJson reverse),("division",toJson division),
    ("factor",toJson (if division then 2 else 1 : Nat)),("original_clauses",toJson (original.map (List.map cwSigned)))]
  if division then
    let equivs := fun boundary => ((e boundary).product (WitnessEquiv.refl Bool)).trans
      (CountedFibers.paddedWitnesses renamed ports boundary)
    cwTransport metadata original p.ports (CNFFreeBit.rows renamed) (CountedFibers.padRetain ports) equivs
      (fun boundary => (CountedFibers.enumeration original p.ports boundary).values.flatMap (fun w => [(w,false),(w,true)]))
      (fun _ source => Json.mkObj [("u",toJson (code source.1.val)),("tag",toJson source.2)])
  else
    cwTransport metadata original p.ports renamed ports e
      (fun boundary => (CountedFibers.enumeration original p.ports boundary).values)
      (fun _ source => Json.mkObj [("u",toJson (code source.val)),("tag",toJson (none : Option Bool))])

def cwPrefix (name : String) (b h u : Nat) : IO Unit := do
  let source := project (CellWidthCodecs.prefixRetain b h) (Testing.WitnessFixtures.bits (b+h) u)
  IO.println (Json.mkObj [("record",toJson "codec"),("kind",toJson name),("b",toJson b),("h",toJson h),("u",toJson u),
    ("code",toJson (BitCodes.encode b source)),("bits",toJson (values source))]).compress

def cwCatalogue (kind : CellWidths.Kind) (h u : Nat) : IO Unit := do
  match kind with
  | .half =>
    let source := project (CellWidthCodecs.prefixRetain 4 h) (Testing.WitnessFixtures.bits (4+h) u)
    IO.println (Json.mkObj [("record",toJson "codec"),("kind",toJson "half"),("b",toJson (4 : Nat)),("h",toJson h),("u",toJson u),
      ("code",toJson (HalfAdder.Catalogue4.project u)),("bits",toJson (values source)),
      ("wanted",toJson (HalfAdder.Catalogue4.wanted (HalfAdder.Catalogue4.project u))),
      ("accepted",toJson (cwTruth .half source))]).compress
  | .full =>
    let source := project (CellWidthCodecs.prefixRetain 5 h) (Testing.WitnessFixtures.bits (5+h) u)
    IO.println (Json.mkObj [("record",toJson "codec"),("kind",toJson "full"),("b",toJson (5 : Nat)),("h",toJson h),("u",toJson u),
      ("code",toJson (FullAdder.Catalogue5.project u)),("bits",toJson (values source)),
      ("wanted",toJson (FullAdder.Catalogue5.wanted (FullAdder.Catalogue5.project u))),
      ("accepted",toJson (cwTruth .full source))]).compress
  | _ => pure ()

def main : IO Unit := do
  cwCounter .half [0,5,6]
  cwCounter .full [0,9,10]
  cwCounter .xor [0,5,6]
  cwCounter .conj [1,2,7]
  cwCounter .disj [0,5,6]
  for kind in [CellWidths.Kind.half,.full,.conj,.disj,.xor] do
    for division in [false,true] do
      cwEmitCell kind "native" (CellWidths.rows kind) (CellWidths.retain kind) (CellWidths.rawWitnesses kind) division
  for division in [false,true] do
    cwEmitCell .half "catalogue" HalfAdderBounds.construction (CellWidthCodecs.prefixRetain 4 0)
      (CellWidths.rawWitnesses .half) division
    cwEmitCell .full "catalogue" FullAdderBounds.construction (CellWidthCodecs.prefixRetain 5 1)
      ((CellWidths.rawWitnesses .full).trans
        (FiniteCNF.reindexWitnesses FullAdderBounds.permutation (CellWidths.rows .full))) division
  for n in List.range 3 do
    for mask in List.range (2^(3^n)) do
      for p in cwPorts n do
        for reverse in (if n==2 then [false,true] else [false]) do
          for division in [false,true] do cwEmitTransport n mask p reverse division
  for b in List.range 7 do
    for h in List.range 4 do
      for u in List.range (2^(b+h)) do cwPrefix "prefix" b h u
  for b in [0,1,3,64,128,129] do
    for h in [0,1,7] do
      for u in ([0,1,2^b-1,2^b,2^(b+h)+2^b-1].mergeSort).eraseDups do cwPrefix "wide" b h u
  for h in List.range 6 do
    for u in List.range (2^(4+h)) do cwCatalogue .half h u
  for h in List.range 5 do
    for u in List.range (2^(5+h)) do cwCatalogue .full h u
