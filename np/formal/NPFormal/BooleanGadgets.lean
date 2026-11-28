import NPFormal.CountContracts

/-! Functional signed gadgets and reference-phase normalization. Repeated and
opposite literals are intentional. These are semantic proofs, not optimality
proofs or machine running-time bounds. -/

namespace NPFormal
namespace BooleanGadgets

def exactOne (a b c : Bool) : Prop :=
  (a && !b && !c || !a && b && !c || !a && !b && c) = true

def nae (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

def exactOneOr (a b z u v w : Bool) : Prop :=
  exactOne a (!z) u ∧ exactOne b (!z) v ∧ exactOne u v w

theorem exactOneOr_iff (a b z u v w : Bool) :
    exactOneOr a b z u v w ↔
      z = (a || b) ∧ u = ((a || b) && !a) ∧ v = ((a || b) && !b) ∧
      w = !(((a || b) && !a) || ((a || b) && !b)) := by
  unfold exactOneOr exactOne
  cases a <;> cases b <;> cases z <;> cases u <;> cases v <;> cases w <;> decide

def exactOneXor (a b z u v w : Bool) : Prop :=
  exactOne a u v ∧ exactOne b u w ∧ exactOne (!z) v w

theorem exactOneXor_iff (a b z u v w : Bool) :
    exactOneXor a b z u v w ↔ z = Bool.xor a b ∧
      u = (!a && !b) ∧ v = (!a && b) ∧ w = (a && !b) := by
  unfold exactOneXor exactOne
  cases a <;> cases b <;> cases z <;> cases u <;> cases v <;> cases w <;> decide

def exactOneAnd (a b z u v w : Bool) : Prop := exactOneOr (!a) (!b) (!z) u v w

theorem exactOneAnd_iff (a b z u v w : Bool) :
    exactOneAnd a b z u v w ↔ z = (a && b) ∧
      u = (a && !b) ∧ v = (!a && b) ∧ w = !((a && !b) || (!a && b)) := by
  unfold exactOneAnd exactOneOr exactOne
  cases a <;> cases b <;> cases z <;> cases u <;> cases v <;> cases w <;> decide

theorem terminal_iff (a : Bool) : exactOne a (!a) (!a) ↔ a = true := by
  unfold exactOne
  cases a <;> decide

def naeOr (a b z reference : Bool) : Prop :=
  nae a b (!z) ∧ nae (!a) z reference ∧ nae (!b) z reference

theorem naeOr_anchored_iff (a b z : Bool) :
    naeOr a b z false ↔ z = (a || b) := by
  unfold naeOr nae
  cases a <;> cases b <;> cases z <;> decide

theorem naeOr_relative_iff (a b z reference : Bool) :
    naeOr a b z reference ↔
      Bool.xor z reference = (Bool.xor a reference || Bool.xor b reference) := by
  unfold naeOr nae
  cases a <;> cases b <;> cases z <;> cases reference <;> decide

theorem nae_complement_iff (a b c : Bool) :
    nae (!a) (!b) (!c) ↔ nae a b c := by
  unfold nae
  cases a <;> cases b <;> cases c <;> decide

def naeXor (a b z reference u v : Bool) : Prop :=
  nae (!a) b u ∧ nae (!a) b (!v) ∧ nae (!a) (!z) (!v) ∧
  nae (!a) (!reference) (!v) ∧ nae (!b) z v ∧ nae (!b) reference v ∧
  nae (!z) (!reference) (!u) ∧ nae (!z) (!reference) (!v)

theorem naeXor_anchored_iff (a b z u v : Bool) :
    naeXor a b z false u v ↔ z = Bool.xor a b ∧ u = (a || !b) ∧ v = (!a || b) := by
  unfold naeXor nae
  cases a <;> cases b <;> cases z <;> cases u <;> cases v <;> decide

theorem naeXor_relative_iff (a b z reference u v : Bool) :
    naeXor a b z reference u v ↔
      Bool.xor z reference = Bool.xor (Bool.xor a reference) (Bool.xor b reference) ∧
      Bool.xor u reference = (Bool.xor a reference || !(Bool.xor b reference)) ∧
      Bool.xor v reference = (!(Bool.xor a reference) || Bool.xor b reference) := by
  unfold naeXor nae
  cases a <;> cases b <;> cases z <;> cases reference <;> cases u <;> cases v <;> decide

def phase {n : Nat} (a : Fin n → Bool) (reference : Bool) : Fin n → Bool :=
  fun i => Bool.xor (a i) reference

theorem phase_involution {n : Nat} (a : Fin n → Bool) (reference : Bool) :
    phase (phase a reference) reference = a := by
  funext i
  change Bool.xor (Bool.xor (a i) reference) reference = a i
  cases reference <;> cases a i <;> rfl

/-- A separately named normalized witness space. The shared reference has
one global phase, regardless of the number of gadgets sharing that bit. -/
def phaseEquiv {n : Nat} (R : Bool × (Fin n → Bool) → Prop)
    (normalize : ∀ reference a, R (reference,a) ↔ R (false,phase a reference)) :
    WitnessEquiv {w // R w} ({a // R (false,a)} × Bool) where
  encode w := (⟨phase w.val.2 w.val.1, (normalize _ _).mp w.property⟩, w.val.1)
  decode w := ⟨(w.2, phase w.1.val w.2), (normalize _ _).mpr (by
    rw [phase_involution]
    exact w.1.property)⟩
  decode_encode w := by
    apply Subtype.ext
    simp only [phase_involution]
  encode_decode w := by
    apply Prod.ext
    · apply Subtype.ext
      exact phase_involution w.1.val w.2
    · rfl

def boolEnumeration : Enumeration Bool :=
  ⟨[false,true],by decide,fun b => by cases b <;> simp⟩

/-- One shared reference multiplies the complete finite model count by two. -/
theorem phase_count_twice {n : Nat} (R : Bool × (Fin n → Bool) → Prop)
    (normalize : ∀ reference a, R (reference,a) ↔ R (false,phase a reference))
    [BEq {a // R (false,a)}] [LawfulBEq {a // R (false,a)}]
    (anchored : Enumeration {a // R (false,a)}) (raw : Enumeration {w // R w}) :
    raw.values.length = anchored.values.length * 2 := by
  calc
    raw.values.length = (anchored.product boolEnumeration).values.length :=
      witness_count_eq (phaseEquiv R normalize) raw (anchored.product boolEnumeration)
    _ = anchored.values.length * 2 := by simp [Enumeration.product_length,boolEnumeration]

theorem phase_count_recover {n : Nat} (R : Bool × (Fin n → Bool) → Prop)
    (normalize : ∀ reference a, R (reference,a) ↔ R (false,phase a reference))
    [BEq {a // R (false,a)}] [LawfulBEq {a // R (false,a)}]
    (anchored : Enumeration {a // R (false,a)}) (raw : Enumeration {w // R w}) :
    raw.values.length / 2 = anchored.values.length := by
  rw [phase_count_twice R normalize anchored raw]
  exact Nat.mul_div_cancel anchored.values.length (by decide)

end BooleanGadgets
end NPFormal
