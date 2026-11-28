import NPFormal.BitCodes
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.FreeCodes

def coding {n : Nat} (predicate : (Fin n → Bool) → Bool) :
    WitnessEquiv {w : Fin n → Bool // predicate w=true}
      {u : Fin (2^n) // predicate ((BitCodes.equivalence n).decode u)=true} :=
  (BitCodes.equivalence n).restrict _ _ (fun w => by rw [(BitCodes.equivalence n).decode_encode])

/-- Lift finite code certificates to ordinary Boolean witnesses once. -/
def free {k n : Nat} (predicate : (Fin n → Bool) → Bool)
    (encode : Fin (2^k) → Fin (2^n)) (decode : Fin (2^n) → Fin (2^k))
    (valid : ∀ u,predicate ((BitCodes.equivalence n).decode (encode u))=true)
    (left : ∀ u,decode (encode u)=u)
    (right : ∀ u,predicate ((BitCodes.equivalence n).decode u)=true → encode (decode u)=u) :
    WitnessEquiv (Fin k → Bool) {w : Fin n → Bool // predicate w=true} :=
  let e : WitnessEquiv (Fin (2^k)) {u : Fin (2^n) // predicate ((BitCodes.equivalence n).decode u)=true} :=
    {encode u := ⟨encode u,valid u⟩
     decode u := decode u.val
     decode_encode := left
     encode_decode u := Subtype.ext (right u.val u.property)}
  ((BitCodes.equivalence k).trans e).trans (coding predicate).symm

end NPFormal.FreeCodes
