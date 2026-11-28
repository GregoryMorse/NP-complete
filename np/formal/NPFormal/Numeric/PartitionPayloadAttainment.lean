import NPFormal.Numeric.PartitionPayloadBounds
import NPFormal.Numeric.FreeThreePartition
import NPFormal.Numeric.FreeCodes
import NPFormal.Numeric.PartitionPolicy
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PartitionPayload
open PartitionCore

def rawExact : PartitionSum.Instance where
  n := 5
  items := FreeThree.output.items
  itemBits := 2
  itemBitsPositive := by decide
  itemsFit i := by
    have fit := FreeThree.output.itemsFit i
    rwa [FreeThree.parameters.2.2.1] at fit
  itemsPositive := FreeThree.positive

def rawExactWitnesses : WitnessEquiv (Fin 3 → Bool) (RawModel rawExact.items) :=
  FreeThree.freeWitnesses.trans ((WitnessEquiv.refl (Fin 5 → Bool)).restrict _ _ (fun w => by
    have total : mass rawExact.items = 6 := by decide
    change decide (weight rawExact.items w = 3) = true ↔ raw rawExact.items w = true
    simp only [raw, decide_eq_true_eq, total]
    omega))

theorem rawExact_parameters : rawExact.n=5 ∧ rawExact.itemBits=2 ∧ payload rawExact=10 :=
  ⟨rfl, rfl, rfl⟩

theorem rawExact_count (items : Fin 5 → Nat) (same : items=rawExact.items) :
    CountCubes.count (raw items)=8 := by
  let e := (WitnessEquiv.refl (Fin 5 → Bool)).restrict
    (fun w => raw rawExact.items w=true) (fun w => raw items w=true) (fun _ => by rw [same]; rfl)
  exact FreeThreePartition.count_free (k:=3) (raw items) (rawExactWitnesses.trans e)

def rawStrictWitnesses : WitnessEquiv ((Fin 3 → Bool) × Bool)
    (RawModel FreeThreePartition.output.items) :=
  (FreeThreePartition.freeWitnesses.product (WitnessEquiv.refl Bool)).trans
    (phaseWitnesses FreeThreePartition.output.items)

@[irreducible]
def normalizedStrictItems (i : Fin 8) : Nat := if i.val < 2 then 1 else if i.val < 4 then 2 else 3

def normalizedStrict : PartitionSum.Instance where
  n := 8
  items := normalizedStrictItems
  itemBits := 2
  itemBitsPositive := by decide
  itemsFit := by unfold normalizedStrictItems; decide
  itemsPositive := by unfold normalizedStrictItems; decide

def strictMasks : List Nat := [54,58,86,90,102,106,112,150,154,166,170,176,198,202,208,224]

def strictEncode (u : Fin 16) : Fin 256 := ⟨strictMasks.getD u.val 0,by
  have checked : ∀ i : Fin 16, strictMasks.getD i.val 0 < 256 := by decide
  exact checked u⟩

def strictDecode (u : Fin 256) : Fin 16 := ⟨strictMasks.idxOf u.val % 16, Nat.mod_lt _ (by decide)⟩

theorem strict_valid (u : Fin 16) :
    truth normalizedStrictItems ((BitCodes.equivalence 8).decode (strictEncode u))=true := by
  have checked : ∀ i : Fin 16,
      truth normalizedStrictItems ((BitCodes.equivalence 8).decode (strictEncode i))=true := by
    unfold normalizedStrictItems
    decide
  exact checked u

theorem strict_source_inverse (u : Fin 16) : strictDecode (strictEncode u)=u := by
  exact (show ∀ i : Fin 16, strictDecode (strictEncode i)=i from by decide) u

set_option maxRecDepth 8192 in
theorem strict_target_inverse (u : Fin 256)
    (valid : truth normalizedStrictItems ((BitCodes.equivalence 8).decode u)=true) :
    strictEncode (strictDecode u)=u := by
  have checked : ∀ i : Fin 256, truth normalizedStrictItems ((BitCodes.equivalence 8).decode i)=true →
      strictEncode (strictDecode i)=i := by
    unfold normalizedStrictItems
    decide
  exact checked u valid

def normalizedStrictBits : WitnessEquiv (Fin 4 → Bool) (Model normalizedStrictItems) :=
  FreeCodes.free (k:=4) (n:=8) (truth normalizedStrictItems) strictEncode strictDecode
    strict_valid strict_source_inverse strict_target_inverse

def normalizedStrictWitnesses : WitnessEquiv (Bool × (Fin 3 → Bool))
    (Model normalizedStrictItems) :=
  (CanonicalColumns.appendBit 3).trans normalizedStrictBits

theorem normalizedStrict_parameters :
    normalizedStrict.n=8 ∧ normalizedStrict.itemBits=2 ∧ payload normalizedStrict=16 :=
  ⟨rfl, rfl, rfl⟩

theorem normalizedStrict_count (items : Fin 8 → Nat) (same : items=normalizedStrictItems) :
    CountCubes.count (truth items)=16 := by
  let e := (WitnessEquiv.refl (Fin 8 → Bool)).restrict
    (fun w => truth normalizedStrictItems w=true) (fun w => truth items w=true) (fun _ => by rw [same]; rfl)
  exact FreeThreePartition.count_free (k:=4) (truth items) (normalizedStrictBits.trans e)

def decisionTrue : PartitionSum.Instance where
  n := 0
  items := Fin.elim0
  itemBits := 1
  itemBitsPositive := by decide
  itemsFit i := Fin.elim0 i
  itemsPositive i := Fin.elim0 i

theorem decisionTrue_attains :
    truth decisionTrue.items Fin.elim0=true ∧ raw decisionTrue.items Fin.elim0=true ∧ payload decisionTrue=0 :=
  ⟨rfl, rfl, rfl⟩

/-- Bridges arbitrary witnessed factor-q presentations to the two count tests. -/
theorem counted_free {n : Nat} (predicate : (Fin n → Bool) → Bool) (q : Nat)
    (e : WitnessEquiv ((Fin 3 → Bool) × Fin q) {w // predicate w=true}) :
    CountCubes.count predicate=8*q := by
  have counted := count_of_equiv predicate e ((CanonicalColumns.columns 3).product (finEnumeration q))
  simpa only [Enumeration.product_length, CanonicalColumns.columns_length, finEnumeration,
    List.length_finRange] using counted

theorem registered_free_minimum (p : NumericILP.SumInstance) (dimension : p.n=3)
    (zero : p.target=0) (free : ∀ i,p.items i=0) (target : PartitionSum.Instance)
    (q : Nat) (positive : 0<q)
    (competitor : WitnessEquiv (Solutions NumericILP.sumProblem p × Fin q)
      (Solutions PartitionSum.problem target)) :
    payload (PartitionPolicy.output p) ≤ payload target := by
  have attained : payload (PartitionPolicy.output p)=14 :=
    (PartitionPolicy.free_parameters p dimension zero free).2.2
  rw [attained]
  apply normalized_uniform_minimum target q positive
  exact counted_free (truth target.items) q
    (((PartitionPolicy.freeModels p dimension zero free).symm.product (WitnessEquiv.refl _)).trans competitor)

end NPFormal.PartitionPayload
