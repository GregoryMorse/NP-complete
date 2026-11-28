import Std

/-! Explicit witness bijections. No complexity or optimality is inferred from
these semantic laws. Valid-witness subtypes retain all declared free choices. -/

namespace NPFormal

structure WitnessEquiv (A B : Type) where
  encode : A → B
  decode : B → A
  decode_encode : ∀ a, decode (encode a) = a
  encode_decode : ∀ b, encode (decode b) = b

namespace WitnessEquiv

def refl (A : Type) : WitnessEquiv A A :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def symm {A B : Type} (e : WitnessEquiv A B) : WitnessEquiv B A :=
  ⟨e.decode, e.encode, e.encode_decode, e.decode_encode⟩

def trans {A B C : Type} (e : WitnessEquiv A B) (f : WitnessEquiv B C) :
    WitnessEquiv A C where
  encode a := f.encode (e.encode a)
  decode c := e.decode (f.decode c)
  decode_encode a := by rw [f.decode_encode, e.decode_encode]
  encode_decode c := by rw [e.encode_decode, f.encode_decode]

theorem encode_injective {A B : Type} (e : WitnessEquiv A B) {a b : A}
    (h : e.encode a = e.encode b) : a = b := by
  have := congrArg e.decode h
  simpa only [e.decode_encode] using this

theorem encode_surjective {A B : Type} (e : WitnessEquiv A B) (b : B) :
    ∃ a, e.encode a = b := ⟨e.decode b, e.encode_decode b⟩

theorem unique_fiber {A B : Type} (e : WitnessEquiv A B) (a : A) :
    ∃ b, e.decode b = a ∧ ∀ c, e.decode c = a → c = b := by
  refine ⟨e.encode a, e.decode_encode a, ?_⟩
  intro b h
  rw [← e.encode_decode b, h]

def transport {A B : Type} (e : WitnessEquiv A B) (P : A → Prop) : B → Prop :=
  fun b => P (e.decode b)

theorem transport_encode {A B : Type} (e : WitnessEquiv A B) (P : A → Prop) (a : A) :
    e.transport P (e.encode a) ↔ P a := by simp [transport, e.decode_encode]

theorem transport_imp {A B : Type} (e : WitnessEquiv A B) (P Q : A → Prop)
    (h : ∀ a, P a → Q a) : ∀ b, e.transport P b → e.transport Q b :=
  fun b => h (e.decode b)

theorem transport_partition {A B : Type} (e : WitnessEquiv A B) (P Q : A → Prop)
    (cover : ∀ a, P a ∨ Q a) (disjoint : ∀ a, ¬(P a ∧ Q a)) :
    (∀ b, e.transport P b ∨ e.transport Q b) ∧
      (∀ b, ¬(e.transport P b ∧ e.transport Q b)) :=
  ⟨fun b => cover (e.decode b), fun b => disjoint (e.decode b)⟩

end WitnessEquiv

structure Problem where
  Instance : Type
  Witness : Instance → Type
  valid : (i : Instance) → Witness i → Prop

def Solutions (P : Problem) (i : P.Instance) := {w : P.Witness i // P.valid i w}

structure ParsimoniousReduction (P Q : Problem) where
  map : P.Instance → Q.Instance
  witnesses : ∀ i, WitnessEquiv (Solutions P i) (Solutions Q (map i))

namespace ParsimoniousReduction

def refl (P : Problem) : ParsimoniousReduction P P :=
  ⟨id, fun i => WitnessEquiv.refl (Solutions P i)⟩

def trans {P Q R : Problem} (f : ParsimoniousReduction P Q)
    (g : ParsimoniousReduction Q R) : ParsimoniousReduction P R :=
  ⟨fun i => g.map (f.map i), fun i => (f.witnesses i).trans (g.witnesses (f.map i))⟩

theorem preserves_decision {P Q : Problem} (r : ParsimoniousReduction P Q) (i : P.Instance) :
    Nonempty (Solutions P i) ↔ Nonempty (Solutions Q (r.map i)) :=
  ⟨fun ⟨w⟩ => ⟨(r.witnesses i).encode w⟩, fun ⟨w⟩ => ⟨(r.witnesses i).decode w⟩⟩

end ParsimoniousReduction
end NPFormal
