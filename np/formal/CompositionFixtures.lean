import NPFormal.PrivateBlocks
import NPFormal.FiniteModels
import NPFormal.BooleanGadgets
import NPFormal.OR4Bounds
import NPFormal.TemplateBridge
import Lean.Data.Json.FromToJson
import Lean.Data.Json.Printer
open NPFormal Lean
open PrivateBlocks

/-- A block carries a copy of the boundary bit and an independent count tag. -/
def wire (q : Nat) (x : Bool) : WitnessEquiv {y : Bool × Fin q // y.1 = x} (Fin q) where
  encode y := y.val.2
  decode tag := ⟨(x,tag),rfl⟩
  decode_encode y := by apply Subtype.ext; apply Prod.ext; exact y.property.symm; rfl
  encode_decode _ := rfl

def wanted (mode : Nat) (x : Bool) : Bool := if mode = 0 then false else if mode = 1 then x else true

def glued (n : Nat) (q : Fin n → Nat) (positive : ∀ i, 0 < q i) (mode : Nat) :=
  PrivateBlocks.glueUniform (fun x => wanted mode x = true) (fun x => wanted mode x = true)
    (fun x (i : Fin n) (y : Bool × Fin (q i)) => y.1 = x) q positive (fun _ _ h _ => h) (fun a => a.property)
    (fun a i => wire (q i) a.val)

def rawPhase (n : Nat) (q : Fin n → Nat) (positive : ∀ i, 0 < q i) (mode : Nat) :=
  PrivateBlocks.sharedPhase (glued n q positive mode) (WitnessEquiv.refl _)

def pureGlued (n mode : Nat) :=
  PrivateBlocks.glueExact (fun x => wanted mode x = true) (fun x => wanted mode x = true)
    (fun x (_ : Fin n) (y : Bool × Fin 1) => y.1 = x)
    (fun _ _ h _ => h) (fun a => a.property) (fun a _ => wire 1 a.val)

abbrev toyProblem : Problem where
  Instance := Nat
  Witness n := Fin n
  valid _ _ := True

def toyUniform (q : Nat → Nat) (positive : ∀ n, 0 < q n) : UniformReduction toyProblem toyProblem where
  map n := n*q n
  factor n := q n
  positive := positive
  witnesses n := (WitnessEquiv.trueSubtype (Fin (n*q n))).trans
    ((WitnessEquiv.finProduct n (q n) (positive n)).symm.trans
      ((WitnessEquiv.trueSubtype (Fin n)).symm.product (WitnessEquiv.refl _)))

def smallWords {A : Type} (alphabet : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => alphabet.flatMap (fun a => (smallWords alphabet n).map (List.cons a))

def signedVars : List (GadgetSubstitution.Signed (Fin 3)) :=
  (List.finRange 3).flatMap (fun i => [⟨i,false⟩,⟨i,true⟩])

def printed (l : GadgetSubstitution.Signed (Fin 3)) : Int :=
  if l.positive then Int.ofNat (l.var.val+1) else -Int.ofNat (l.var.val+1)

def main : IO Unit := do
  for n in List.range 5 do
    let choices := (PrivateBlocks.enumeration n (fun _ => Fin 3) (fun _ => finEnumeration 3)).values
    for choice in choices do
      let q := fun i => (choice i).val+1
      let positive := fun i => Nat.zero_lt_succ (choice i).val
      let e := PrivateBlocks.code n q positive
      for tag in List.finRange (PrivateBlocks.product n q) do
        let values := e.decode tag
        IO.println (Json.mkObj [("kind",toJson "mixed-code"),
          ("factors",toJson ((List.finRange n).map q)),("tag",toJson tag.val),
          ("values",toJson ((List.finRange n).map (fun i => (values i).val))),
          ("retag",toJson (e.encode values).val)]).compress
  for n in List.range 4 do
    let choices := (PrivateBlocks.enumeration n (fun _ => Fin 4) (fun _ => finEnumeration 4)).values
    for choice in choices do
      let q := fun i => (choice i).val
      let e := PrivateBlocks.enumeration n (fun i => Fin (q i)) (fun i => finEnumeration (q i))
      IO.println (Json.mkObj [("kind",toJson "enumeration"),("factors",toJson ((List.finRange n).map q)),
        ("values",toJson (e.values.map (fun a => (List.finRange n).map (fun i => (a i).val))))]).compress
  for n in List.range 4 do
    let choices := (PrivateBlocks.enumeration n (fun _ => Fin 3) (fun _ => finEnumeration 3)).values
    for choice in choices do
      let q := fun i => (choice i).val+1
      let positive := fun i => Nat.zero_lt_succ (choice i).val
      let helpers := PrivateBlocks.enumeration n (fun i => Bool × Fin (q i))
        (fun i => BooleanGadgets.boolEnumeration.product (finEnumeration (q i)))
      for mode in List.range 3 do
        let e := glued n q positive mode
        let phase := rawPhase n q positive mode
        for raw in (BooleanGadgets.boolEnumeration.product helpers).values do
          let accepted := wanted mode raw.1 && (List.finRange n).all (fun i => (raw.2 i).1 == raw.1)
          let base := [("kind",toJson "glue"),("factors",toJson ((List.finRange n).map q)),("mode",toJson mode),
            ("boundary",toJson raw.1),("wires",toJson ((List.finRange n).map (fun i => (raw.2 i).1))),
            ("tags",toJson ((List.finRange n).map (fun i => (raw.2 i).2.val))),("accepted",toJson accepted)]
          if h : accepted = true then
            let model : PrivateBlocks.Target (fun x => wanted mode x = true) (fun x i (y : Bool × Fin (q i)) => y.1 = x) :=
              ⟨raw,by simpa [accepted,List.all_eq_true] using h⟩
            let encoded := e.encode model
            let decoded := e.decode encoded
            IO.println (Json.mkObj (base ++ [("tag",toJson encoded.2.val),("decoded_boundary",toJson decoded.val.1),
              ("decoded_wires",toJson ((List.finRange n).map (fun i => (decoded.val.2 i).1))),
              ("decoded_tags",toJson ((List.finRange n).map (fun i => (decoded.val.2 i).2.val))),
              ("phase_tags",toJson ([false,true].map (fun f => (phase.encode (model,f)).2.val)))])).compress
          else IO.println (Json.mkObj base).compress
  let clauses := (List.range 3).flatMap (smallWords signedVars)
  for count in List.range 3 do
    for rows in smallWords clauses count do
      IO.println (Json.mkObj [("kind",toJson "width"),("clauses",toJson (rows.map (List.map printed))),
        ("models",toJson ((List.range 8).map (fun u => GadgetSubstitution.evaluate .cnf rows (TemplateBridge.world 3 u))))]).compress

  for u in List.range 16 do
    let a := TemplateBridge.world 4 u
    let exactModels := (CanonicalColumns.columns 1).values.map (fun y => GadgetSubstitution.evaluate .cnf OR4Bounds.exactRows (Sum.elim a y))
    let decisionModels := (CanonicalColumns.columns 1).values.map (fun y => GadgetSubstitution.evaluate .cnf OR4Bounds.decisionRows (Sum.elim a y))
    let strictModels := (CanonicalColumns.columns 2).values.map (fun y => GadgetSubstitution.evaluate .cnf OR4Bounds.strictRows (Sum.elim a y))
    IO.println (Json.mkObj [("kind",toJson "or4"),("boundary",toJson u),("exact",toJson exactModels),
      ("decision",toJson decisionModels),("strict",toJson strictModels)]).compress

  for n in List.range 5 do
    for mode in List.range 3 do
      let e := pureGlued n mode
      for x in [false,true] do
        if hx : wanted mode x = true then
          let sourceModel := (⟨x,hx⟩ : {x // wanted mode x = true})
          let target := e.decode sourceModel
          IO.println (Json.mkObj [("kind",toJson "pure-glue"),("blocks",toJson n),("mode",toJson mode),("source",toJson x),
            ("wires",toJson ((List.finRange n).map (fun i => (target.val.2 i).1))),
            ("tags",toJson ((List.finRange n).map (fun i => (target.val.2 i).2.val))),
            ("decoded",toJson (e.encode target).val)]).compress
  let first := toyUniform (fun _ => 2) (fun _ => by decide)
  let second := toyUniform (fun n => n+1) (fun n => Nat.zero_lt_succ n)
  let route := first.trans second
  for n in List.range 5 do
    IO.println (Json.mkObj [("kind",toJson "route-case"),("source_instance",toJson n),
      ("middle_instance",toJson (first.map n)),("target_instance",toJson (route.map n)),
      ("factor",toJson (route.factor n))]).compress
    for w in List.finRange (route.map n) do
      let target := (⟨w,True.intro⟩ : Solutions toyProblem (route.map n))
      let image := (route.witnesses n).encode target
      let inverse := (route.witnesses n).decode image
      IO.println (Json.mkObj [("kind",toJson "route-witness"),("source_instance",toJson n),("target",toJson w.val),
        ("source",toJson image.1.val.val),("tag",toJson image.2.val),("back",toJson inverse.val.val)]).compress
