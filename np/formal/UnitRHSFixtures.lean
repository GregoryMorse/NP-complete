import Lean.Elab.Deriving.FromToJson
import NPFormal.Testing.BooleanWitnessFixtures
import NPFormal.UnitRHSStrict
open Lean NPFormal UnitRHSEquality Testing.BooleanWitnessFixtures

structure UnitCase where
  id : String
  coefficient : List Int
  target : Int
  label : String
  source_bits : List Nat
  deriving FromJson,ToJson

structure UnitInventory where
  schema_version : Nat
  cases : List UnitCase
  deriving FromJson

def unitParameters (p : BinaryILP.Instance) : Json :=
  Json.mkObj [("n",toJson p.n),("matrix",toJson (p.rows.map (fun r => (List.finRange p.n).map r.coefficient))),
    ("rhs",toJson (p.rows.map BinaryILP.Row.rhs)),("coefficient_bits",toJson p.coefficientBits),
    ("rhs_bits",toJson p.rhsBits),("nonzeros",toJson (BinaryILP.nonzeros p)),
    ("payload_bits",toJson (BinaryILP.payload p))]

def unitForward {n : Nat} (predicate : (Fin n → Bool) → Bool) : Array Json :=
  ((List.range (2^n)).map (fun u => Json.mkObj [("u",toJson u),("accepted",toJson (predicate (bits n u)))])).toArray

def unitSumInstance (c : UnitCase) : Except String NumericILP.SumInstance := do
  if c.source_bits.length != 2 || !c.coefficient.all (fun z => decide (0≤z)) || c.target<0 then
    throw "invalid declared subset-sum source"
  let b := c.source_bits.getD 0 0
  let t := c.source_bits.getD 1 0
  let items := fun i : Fin c.coefficient.length => (c.coefficient.getD i.val 0).toNat
  if valid : 0<b ∧ 0<t ∧ (∀ i, items i<2^b) ∧ c.target.toNat<2^t then
    return ⟨c.coefficient.length,items,c.target.toNat,b,t,valid.1,valid.2.1,valid.2.2.1,valid.2.2.2⟩
  else throw "declared subset-sum fields do not fit"

def unitEmit (c : UnitCase) : IO Unit := do
  if c.source_bits.isEmpty then
    let n := c.coefficient.length
    let a := fun i : Fin n => c.coefficient.getD i.val 0
    let predicate := truth a c.target
    let f := output a c.target
    emit [("case",toJson c),("division",toJson false),("parameters",unitParameters f)] (ILPCountBounds.truth f)
      (witnesses a c.target) (FiniteModels.filterEnumeration (CanonicalColumns.columns n) predicate)
      (fun source => Json.mkObj [("bits",toJson (values source.val)),("tag",Json.null)]) (unitForward predicate)
    let g := UnitRHSStrict.output a c.target
    emit [("case",toJson c),("division",toJson true),("parameters",unitParameters g)] (ILPCountBounds.truth g)
      (UnitRHSStrict.witnesses a c.target)
      ((FiniteModels.filterEnumeration (CanonicalColumns.columns n) predicate).product BooleanGadgets.boolEnumeration)
      (fun source => Json.mkObj [("bits",toJson (values source.1.val)),("tag",toJson source.2)]) (unitForward predicate)
  else
    let p ← IO.ofExcept (unitSumInstance c)
    let f := sumOutput p
    emit [("case",toJson c),("division",toJson false),("parameters",unitParameters f)] (ILPCountBounds.truth f)
      (sumWitnesses p) (FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (NumericILP.sumTruth p))
      (fun source => Json.mkObj [("bits",toJson (values source.val)),("tag",Json.null)]) (unitForward (NumericILP.sumTruth p))
    let g := UnitRHSStrict.sumOutput p
    emit [("case",toJson c),("division",toJson true),("parameters",unitParameters g)] (ILPCountBounds.truth g)
      (UnitRHSStrict.sumWitnesses p)
      ((FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (NumericILP.sumTruth p)).product BooleanGadgets.boolEnumeration)
      (fun source => Json.mkObj [("bits",toJson (values source.1.val)),("tag",toJson source.2)]) (unitForward (NumericILP.sumTruth p))

def main (args : List String) : IO Unit := do
  let path ← IO.ofExcept (match args.head? with | some p => .ok p | none => .error "unit equality inventory path required")
  let raw ← IO.FS.readFile path
  let parsed ← IO.ofExcept (Json.parse raw)
  let inventory ← IO.ofExcept (fromJson? parsed : Except String UnitInventory)
  if inventory.schema_version != 1 then throw (IO.userError "unsupported unit equality schema")
  for c in inventory.cases do
    if c.coefficient.length>6 then throw (IO.userError "complete equality worlds exceed six source bits")
    unitEmit c
