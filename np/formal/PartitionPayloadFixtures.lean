import NPFormal.Numeric.PartitionPayloadAttainment
import Lean.Data.Json
set_option autoImplicit false

open Lean NPFormal PartitionCore PartitionPayload

private def spectrum (n : Nat) : List Json :=
  (List.range (n+1)).flatMap fun ones =>
    (List.range (n-ones+1)).map fun twos =>
      let count := SubsetCoefficients.rawCount (grouped ones twos (n-ones-twos))
      toJson [n,ones,twos,count,count/2]

private def codec {k : Nat} (name : String) (p : PartitionSum.Instance)
    (predicate : (Fin p.n → Bool) → Bool)
    (e : WitnessEquiv (Fin k → Bool) {w // predicate w=true}) : Json :=
  let source := (List.finRange (2^k)).map fun u =>
    let w := e.encode ((BitCodes.equivalence k).decode u)
    toJson [u.val,BitCodes.encode p.n w.val,BitCodes.encode k (e.decode w)]
  let target := (List.finRange (2^p.n)).map fun u =>
    let w := (BitCodes.equivalence p.n).decode u
    if valid : predicate w=true then
      let v := e.decode ⟨w,valid⟩
      toJson [u.val,BitCodes.encode k v,BitCodes.encode p.n (e.encode v).val]
    else toJson ([u.val] : List Nat)
  Json.mkObj [("name",toJson name),("items",toJson ((List.finRange p.n).map p.items)),
    ("item_bits",toJson p.itemBits),("payload",toJson (payload p)),
    ("source",toJson source),("target",toJson target)]

private def rawStrictBits : WitnessEquiv (Fin 4 → Bool) (RawModel FreeThreePartition.output.items) :=
  ((CanonicalColumns.appendBit 3).symm.trans
    (⟨fun x => (x.2,x.1),fun x => (x.2,x.1),fun _ => rfl,fun _ => rfl⟩ :
      WitnessEquiv (Bool × (Fin 3 → Bool)) ((Fin 3 → Bool) × Bool))).trans rawStrictWitnesses

def main : IO Unit := do
  let decision := [truth decisionTrue.items Fin.elim0,raw decisionTrue.items Fin.elim0]
  let data := Json.mkObj [
    ("spectrum",toJson (spectrum 6 ++ spectrum 7)),
    ("unit",toJson ((List.range 16).map fun n => [n,unitRaw n,unitNormalized n])),
    ("decision",toJson decision),
    ("codecs",toJson [
      codec "raw_exact" rawExact (raw rawExact.items) rawExactWitnesses,
      codec "normalized_exact" FreeThreePartition.output (truth FreeThreePartition.output.items)
        FreeThreePartition.freeWitnesses,
      codec "raw_strict" FreeThreePartition.output (raw FreeThreePartition.output.items) rawStrictBits,
      codec "normalized_strict" normalizedStrict (truth normalizedStrictItems) normalizedStrictBits])]
  IO.println data.compress
