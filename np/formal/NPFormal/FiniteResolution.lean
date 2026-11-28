import NPFormal.Witness
set_option autoImplicit false

namespace NPFormal.FiniteResolution

def empty {A B : Type} (left : A → False) (right : B → False) : WitnessEquiv A B where
  encode a := False.elim (left a)
  decode b := False.elim (right b)
  decode_encode a := False.elim (left a)
  encode_decode b := False.elim (right b)

def singleton {A B : Type} (a : A) (left : ∀ x, x=a) (b : B) (right : ∀ y, y=b) : WitnessEquiv A B where
  encode _ := b
  decode _ := a
  decode_encode x := (left x).symm
  encode_decode y := (right y).symm

end NPFormal.FiniteResolution
