import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CountedSpan

/-- Two explicit positive tag sets allow both count expansion and contraction. -/
structure Span (A B : Type) where
  leftTags : Nat
  rightTags : Nat
  leftPositive : 0<leftTags
  rightPositive : 0<rightTags
  witnesses : WitnessEquiv (A × Fin leftTags) (B × Fin rightTags)

def rotate (A B C : Type) : WitnessEquiv ((A × B) × C) ((A × C) × B) where
  encode w := ((w.1.1,w.2),w.1.2)
  decode w := ((w.1.1,w.2),w.1.2)
  decode_encode _ := rfl
  encode_decode _ := rfl

def transWitnesses {A B C : Type} {l r s t : Nat} (positiveS : 0<s) (positiveT : 0<t)
    (e : WitnessEquiv (A × Fin l) (B × Fin r))
    (f : WitnessEquiv (B × Fin s) (C × Fin t)) :
    WitnessEquiv (A × Fin (l*s)) (C × Fin (r*t)) :=
  ((((((((WitnessEquiv.refl A).product (WitnessEquiv.finProduct l s positiveS).symm).trans
      (WitnessEquiv.assoc A (Fin l) (Fin s)).symm).trans
      (e.product (WitnessEquiv.refl (Fin s)))).trans
      (rotate B (Fin r) (Fin s))).trans
      (f.product (WitnessEquiv.refl (Fin r)))).trans
      (rotate C (Fin t) (Fin r))).trans
      (WitnessEquiv.assoc C (Fin r) (Fin t))).trans
      ((WitnessEquiv.refl C).product (WitnessEquiv.finProduct r t positiveT))

def trans {A B C : Type} (e : Span A B) (f : Span B C) : Span A C where
  leftTags := e.leftTags*f.leftTags
  rightTags := e.rightTags*f.rightTags
  leftPositive := Nat.mul_pos e.leftPositive f.leftPositive
  rightPositive := Nat.mul_pos e.rightPositive f.rightPositive
  witnesses := transWitnesses f.leftPositive f.rightPositive e.witnesses f.witnesses

theorem nonempty {A B : Type} (e : Span A B) : Nonempty A ↔ Nonempty B :=
  ⟨fun ⟨a⟩ => ⟨(e.witnesses.encode (a,⟨0,e.leftPositive⟩)).1⟩,
    fun ⟨b⟩ => ⟨(e.witnesses.decode (b,⟨0,e.rightPositive⟩)).1⟩⟩

theorem count_balance {A B : Type} [BEq B] [LawfulBEq B] (e : Span A B)
    (ea : Enumeration A) (eb : Enumeration B) :
    ea.values.length*e.leftTags=eb.values.length*e.rightTags := by
  have counted := witness_count_eq e.witnesses (ea.product (finEnumeration e.leftTags))
    (eb.product (finEnumeration e.rightTags))
  simpa only [Enumeration.product_length,finEnumeration,List.length_finRange] using counted

theorem count_recover {A B : Type} [BEq B] [LawfulBEq B] (e : Span A B)
    (ea : Enumeration A) (eb : Enumeration B) :
    eb.values.length*e.rightTags/e.leftTags=ea.values.length := by
  rw [← count_balance e ea eb]
  exact Nat.mul_div_cancel _ e.leftPositive

def ofExact {A B : Type} (e : WitnessEquiv A B) : Span A B where
  leftTags := 1
  rightTags := 1
  leftPositive := by decide
  rightPositive := by decide
  witnesses := ((unitProduct A).trans e).trans (unitProduct B).symm

def ofUniform {A B : Type} {q : Nat} (positive : 0<q)
    (e : WitnessEquiv B (A × Fin q)) : Span A B where
  leftTags := q
  rightTags := 1
  leftPositive := positive
  rightPositive := by decide
  witnesses := e.symm.trans (unitProduct B).symm

structure Reduction (P Q : Problem) where
  map : P.Instance → Q.Instance
  certificate : ∀ input,Span (Solutions P input) (Solutions Q (map input))

def toDecision {P Q : Problem} (r : Reduction P Q) : DecisionReduction P Q where
  map := r.map
  correct input := nonempty (r.certificate input)

def ofParsimonious {P Q : Problem} (r : ParsimoniousReduction P Q) : Reduction P Q where
  map := r.map
  certificate input := ofExact (r.witnesses input)

def ofUniformReduction {P Q : Problem} (r : UniformReduction P Q) : Reduction P Q where
  map := r.map
  certificate input := ofUniform (r.positive input) (r.witnesses input)

def compose {P Q R : Problem} (f : Reduction P Q) (g : Reduction Q R) : Reduction P R where
  map input := g.map (f.map input)
  certificate input := trans (f.certificate input) (g.certificate (f.map input))

end NPFormal.CountedSpan
