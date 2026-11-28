import NPFormal.CountContracts
set_option linter.unusedSimpArgs false

namespace NPFormal
namespace WitnessEquiv

/-- Predicate transport makes finite code certificates usable on vector witnesses. -/
def restrict {A B : Type} (e : WitnessEquiv A B) (P : A → Prop) (Q : B → Prop)
    (valid : ∀ a, P a ↔ Q (e.encode a)) : WitnessEquiv {a // P a} {b // Q b} where
  encode a := ⟨e.encode a.val, (valid a.val).mp a.property⟩
  decode b := ⟨e.decode b.val, (valid (e.decode b.val)).mpr (by rw [e.encode_decode]; exact b.property)⟩
  decode_encode a := Subtype.ext (e.decode_encode a.val)
  encode_decode b := Subtype.ext (e.encode_decode b.val)


def product {A B C D : Type} (e : WitnessEquiv A B) (f : WitnessEquiv C D) :
    WitnessEquiv (A × C) (B × D) where
  encode w := (e.encode w.1,f.encode w.2)
  decode w := (e.decode w.1,f.decode w.2)
  decode_encode w := by cases w; simp [e.decode_encode,f.decode_encode]
  encode_decode w := by cases w; simp [e.encode_decode,f.encode_decode]

/-- Independent component recodings compose pointwise. A concrete source
must first justify the independent-product decomposition. -/
def pi {I : Type} {A B : I → Type} (e : ∀ i, WitnessEquiv (A i) (B i)) :
    WitnessEquiv (∀ i, A i) (∀ i, B i) where
  encode a i := (e i).encode (a i)
  decode b i := (e i).decode (b i)
  decode_encode a := by funext i; exact (e i).decode_encode (a i)
  encode_decode b := by funext i; exact (e i).encode_decode (b i)

def assoc (A B C : Type) : WitnessEquiv ((A × B) × C) (A × (B × C)) where
  encode w := (w.1.1,(w.1.2,w.2))
  decode w := ((w.1,w.2.1),w.2.2)
  decode_encode _ := rfl
  encode_decode _ := rfl

/-- Explicit mixed-radix pairing. The positive divisor prevents loss of a
count tag; empty witness spaces remain handled by the surrounding equivalence. -/
def finProduct (p q : Nat) (positive : 0 < q) : WitnessEquiv (Fin p × Fin q) (Fin (p*q)) where
  encode w := ⟨w.1.val*q+w.2.val,by
    have h1 := Nat.add_lt_add_left w.2.isLt (w.1.val*q)
    have h2 : (w.1.val+1)*q ≤ p*q := Nat.mul_le_mul_right q w.1.isLt
    simp only [Nat.add_mul,Nat.one_mul] at h2
    exact Nat.lt_of_lt_of_le h1 h2⟩
  decode w := (⟨w.val/q,(Nat.div_lt_iff_lt_mul positive).mpr w.isLt⟩,
    ⟨w.val%q,Nat.mod_lt _ positive⟩)
  decode_encode w := by
    apply Prod.ext <;> apply Fin.ext
    · change (w.1.val*q+w.2.val)/q = w.1.val
      rw [Nat.mul_comm w.1.val q,Nat.mul_add_div positive]
      simp [Nat.div_eq_of_lt w.2.isLt]
    · simp [Nat.add_mod,Nat.mod_eq_of_lt w.2.isLt]
  encode_decode w := by
    apply Fin.ext
    simpa only [Nat.mul_comm] using Nat.div_add_mod w.val q

def trueSubtype (A : Type) : WitnessEquiv {_a : A // True} A where
  encode a := a.val
  decode a := ⟨a,True.intro⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def finCast {p q : Nat} (h : p = q) : WitnessEquiv (Fin p) (Fin q) := by
  cases h
  exact refl _

/-- The same witness algebra serves route composition and a single shared
phase after a family of private blocks. -/
def uniformTrans {A B C : Type} {p q : Nat} (positive : 0 < q)
    (e : WitnessEquiv B (A × Fin p)) (f : WitnessEquiv C (B × Fin q)) :
    WitnessEquiv C (A × Fin (p*q)) :=
  f.trans (((e.product (refl _)).trans (assoc _ _ _)).trans
    ((refl _).product (finProduct p q positive)))

def boolFin : WitnessEquiv Bool (Fin 2) where
  encode b := ⟨if b then 1 else 0,by cases b <;> decide⟩
  decode i := i.val == 1
  decode_encode b := by cases b <;> rfl
  encode_decode i := by
    apply Fin.ext
    have h := i.isLt
    have cases : i.val = 0 ∨ i.val = 1 := by omega
    rcases cases with h0 | h1
    · simp [h0]
    · simp [h1]

end WitnessEquiv

def ParsimoniousReduction.toUniform {P Q : Problem} (r : ParsimoniousReduction P Q) :
    UniformReduction P Q where
  map := r.map
  factor _ := 1
  positive _ := by decide
  witnesses i := (r.witnesses i).symm.trans (unitProduct (Solutions P i)).symm

namespace UniformReduction

/-- Factors are evaluated at the actual intermediate instance, never inferred
from an aggregate count ratio or multiplied once per decoded witness. -/
def trans {P Q R : Problem} (f : UniformReduction P Q) (g : UniformReduction Q R) :
    UniformReduction P R where
  map i := g.map (f.map i)
  factor i := f.factor i * g.factor (f.map i)
  positive i := Nat.mul_pos (f.positive i) (g.positive (f.map i))
  witnesses i := WitnessEquiv.uniformTrans (g.positive (f.map i)) (f.witnesses i) (g.witnesses (f.map i))

theorem trans_factor {P Q R : Problem} (f : UniformReduction P Q) (g : UniformReduction Q R)
    (i : P.Instance) : (f.trans g).factor i = f.factor i*g.factor (f.map i) := rfl

end UniformReduction
end NPFormal
