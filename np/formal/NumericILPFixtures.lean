import Lean.Elab.Deriving.FromToJson
import NPFormal.NumericILP
import NPFormal.ProjectedILP
import NPFormal.Testing.BooleanWitnessFixtures
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

open Lean NPFormal NumericILP Testing.BooleanWitnessFixtures

structure NumericCase where
  id : String
  kind : String
  upper : List Nat
  lower : List Nat
  ceiling : Nat
  floor : Nat
  bits : List Nat
  label : String
  deriving FromJson,ToJson

structure NumericInventory where
  schema_version : Nat
  cases : List NumericCase
  deriving FromJson

def sumInstance (c : NumericCase) : Except String SumInstance := do
  if c.kind != "sum" || c.lower != c.upper || c.floor != c.ceiling || c.bits.length != 2 then
    throw "invalid subset-sum profile"
  let b := c.bits.getD 0 0
  let t := c.bits.getD 1 0
  if legal : 0<b ∧ 0<t ∧ (∀ i : Fin c.upper.length, c.upper.getD i.val 0<2^b) ∧ c.ceiling<2^t then
    return ⟨c.upper.length,fun i => c.upper.getD i.val 0,c.ceiling,b,t,
      legal.1,legal.2.1,legal.2.2.1,legal.2.2.2⟩
  else throw "unsigned subset-sum fields do not fit"

def knapsackInstance (c : NumericCase) : Except String KnapsackInstance := do
  if c.kind != "knapsack" || c.lower.length != c.upper.length || c.bits.length != 4 then
    throw "invalid knapsack profile"
  let bw := c.bits.getD 0 0
  let bp := c.bits.getD 1 0
  let bc := c.bits.getD 2 0
  let bg := c.bits.getD 3 0
  if legal : 0<bw ∧ 0<bp ∧ 0<bc ∧ 0<bg ∧
      (∀ i : Fin c.upper.length, c.upper.getD i.val 0<2^bw) ∧
      (∀ i : Fin c.upper.length, c.lower.getD i.val 0<2^bp) ∧
      c.ceiling<2^bc ∧ c.floor<2^bg then
    return ⟨c.upper.length,fun i => c.upper.getD i.val 0,fun i => c.lower.getD i.val 0,
      c.ceiling,c.floor,bw,bp,bc,bg,legal.1,legal.2.1,legal.2.2.1,legal.2.2.2.1,
      legal.2.2.2.2.1,legal.2.2.2.2.2.1,legal.2.2.2.2.2.2.1,legal.2.2.2.2.2.2.2⟩
  else throw "unsigned knapsack fields do not fit"

def matrix (p : BinaryILP.Instance) : List (List Int) :=
  p.rows.map (fun r => (List.finRange p.n).map r.coefficient)

def ilpParameters (p : BinaryILP.Instance) : Json :=
  Json.mkObj [("n",toJson p.n),("matrix",toJson (matrix p)),("rhs",toJson (p.rows.map BinaryILP.Row.rhs)),
    ("coefficient_bits",toJson p.coefficientBits),("rhs_bits",toJson p.rhsBits),
    ("nonzeros",toJson (BinaryILP.nonzeros p)),("payload_bits",toJson (BinaryILP.payload p))]

def knapsackParameters (p : KnapsackInstance) : Json :=
  Json.mkObj [("n",toJson p.n),("weights",toJson ((List.finRange p.n).map p.weights)),
    ("profits",toJson ((List.finRange p.n).map p.profits)),("capacity",toJson p.capacity),
    ("goal",toJson p.goal),("bits",toJson [p.weightBits,p.profitBits,p.capacityBits,p.goalBits])]

def forward {n : Nat} (truth : (Fin n → Bool) → Bool) : Array Json :=
  ((List.range (2^n)).map (fun u => Json.mkObj [("u",toJson u),("accepted",toJson (truth (bits n u)))])).toArray

def emitSum (c : NumericCase) : IO Unit := do
  let p ← IO.ofExcept (sumInstance c)
  let sources := FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (sumTruth p)
  let describe := fun w : Solutions sumProblem p => toJson (values w.val)
  let f := sumOutput p
  emit [("case",toJson c),("route",toJson "ilp"),("parameters",ilpParameters f)]
    (ILPCountBounds.truth f) (sumWitnesses p) sources describe (forward (sumTruth p))
  let k := sumToKnapsack p
  emit [("case",toJson c),("route",toJson "knapsack"),("parameters",knapsackParameters k)]
    (knapsackTruth k) (sumToKnapsackWitnesses p) sources describe (forward (sumTruth p))

def emitKnapsack (c : NumericCase) : IO Unit := do
  let p ← IO.ofExcept (knapsackInstance c)
  let sources := FiniteModels.filterEnumeration (CanonicalColumns.columns p.n) (knapsackTruth p)
  let describe := fun w : Solutions knapsackProblem p => toJson (values w.val)
  let f := knapsackOutput p
  emit [("case",toJson c),("route",toJson "ilp"),("parameters",ilpParameters f)]
    (ILPCountBounds.truth f) (knapsackWitnesses p) sources describe (forward (knapsackTruth p))

def main (args : List String) : IO Unit := do
  let path ← IO.ofExcept (match args.head? with | some path => .ok path | none => .error "numeric fixture path required")
  let data ← IO.FS.readFile path
  let parsed ← IO.ofExcept (Json.parse data)
  let inventory ← IO.ofExcept (fromJson? parsed : Except String NumericInventory)
  if inventory.schema_version != 1 then throw (IO.userError "unsupported inventory version")
  for c in inventory.cases do
    if c.upper.length>3 then throw (IO.userError "complete fixture enumeration exceeds three bits")
    if c.kind=="sum" then emitSum c
    else if c.kind=="knapsack" then emitKnapsack c
    else throw (IO.userError "unknown numeric family")
