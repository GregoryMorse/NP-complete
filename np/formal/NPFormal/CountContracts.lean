import NPFormal.Counting

/-! The three semantic contracts. A uniform factor is a witness equivalence
with a finite product, rather than an integer ratio observed in examples.
Polynomial time is an additional obligation, independent of these laws. -/

namespace NPFormal

structure DecisionReduction (P Q : Problem) where
  map : P.Instance → Q.Instance
  correct : ∀ i, Nonempty (Solutions P i) ↔ Nonempty (Solutions Q (map i))

def ParsimoniousReduction.toDecision {P Q : Problem} (r : ParsimoniousReduction P Q) :
    DecisionReduction P Q := ⟨r.map,r.preserves_decision⟩

structure UniformReduction (P Q : Problem) where
  map : P.Instance → Q.Instance
  factor : P.Instance → Nat
  positive : ∀ i, 0 < factor i
  witnesses : ∀ i, WitnessEquiv (Solutions Q (map i)) (Solutions P i × Fin (factor i))

def UniformReduction.toDecision {P Q : Problem} (r : UniformReduction P Q) :
    DecisionReduction P Q where
  map := r.map
  correct i := ⟨fun ⟨a⟩ => ⟨(r.witnesses i).decode (a,⟨0,r.positive i⟩)⟩,
    fun ⟨b⟩ => ⟨((r.witnesses i).encode b).1⟩⟩

def unitProduct (A : Type) : WitnessEquiv (A × Fin 1) A where
  encode := Prod.fst
  decode a := (a,0)
  decode_encode a := by
    apply Prod.ext
    · rfl
    · apply Fin.ext
      have h := a.2.isLt
      change 0 = a.2.val
      omega
  encode_decode _ := rfl

/-- Factor one and pure parsimony are the same witness contract. -/
def removeUnitFactor {A B : Type} (e : WitnessEquiv B (A × Fin 1)) : WitnessEquiv B A :=
  e.trans (unitProduct A)

def Enumeration.product {A B : Type} (ea : Enumeration A) (eb : Enumeration B) :
    Enumeration (A × B) where
  values := ea.values.flatMap (fun a => eb.values.map (fun b => (a,b)))
  nodup := by
    apply List.pairwise_flatMap.mpr
    constructor
    · intro a _
      exact eb.nodup.map (fun b => (a,b)) (fun _ _ h he => h (congrArg Prod.snd he))
    · apply ea.nodup.imp
      intro a b hab x hx y hy he
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      exact hab (congrArg Prod.fst he)
  complete w := List.mem_flatMap.mpr ⟨w.1,ea.complete _,
    List.mem_map.mpr ⟨w.2,eb.complete _,rfl⟩⟩

theorem Enumeration.product_length {A B : Type} (ea : Enumeration A) (eb : Enumeration B) :
    (ea.product eb).values.length = ea.values.length * eb.values.length := by
  change (ea.values.flatMap (fun a => eb.values.map (fun b => (a,b)))).length = _
  induction ea.values with
  | nil => simp
  | cons a xs ih => simp [List.flatMap_cons, ih, Nat.add_mul, Nat.add_comm]

def finEnumeration (n : Nat) : Enumeration (Fin n) :=
  ⟨List.finRange n,List.nodup_finRange n,List.mem_finRange⟩

/-- A structural uniform-factor equivalence implies the exact count law. -/
theorem uniform_count_eq {A B : Type} [BEq A] [LawfulBEq A] {q : Nat}
    (e : WitnessEquiv B (A × Fin q)) (ea : Enumeration A) (eb : Enumeration B) :
    eb.values.length = ea.values.length * q := by
  calc
    eb.values.length = (ea.product (finEnumeration q)).values.length :=
      witness_count_eq e eb (ea.product (finEnumeration q))
    _ = ea.values.length * q := by simp [Enumeration.product_length,finEnumeration]

/-- Division is justified by the proved count law and a positive factor. -/
theorem uniform_count_recover {A B : Type} [BEq A] [LawfulBEq A] {q : Nat}
    (e : WitnessEquiv B (A × Fin q)) (hq : 0 < q)
    (ea : Enumeration A) (eb : Enumeration B) :
    eb.values.length / q = ea.values.length := by
  rw [uniform_count_eq e ea eb]
  exact Nat.mul_div_cancel ea.values.length hq

end NPFormal
