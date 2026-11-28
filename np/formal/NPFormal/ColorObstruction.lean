import NPFormal.Witness

namespace NPFormal

inductive Color where
  | red | green | blue
  deriving DecidableEq

def Color.next : Color → Color
  | .red => .green
  | .green => .blue
  | .blue => .red

theorem Color.next_injective (a b : Color) (h : a.next = b.next) : a = b := by
  cases a <;> cases b <;> simp_all [Color.next]

theorem Color.next_ne (a : Color) : a.next ≠ a := by cases a <;> decide
theorem Color.next_next_ne (a : Color) : a.next.next ≠ a := by cases a <;> decide

def Proper {V : Type} (edges : List (V × V)) (c : V → Color) : Prop :=
  ∀ edge ∈ edges, c edge.1 ≠ c edge.2

def rotate {V : Type} {edges : List (V × V)}
    (c : {c : V → Color // Proper edges c}) : {c : V → Color // Proper edges c} :=
  ⟨fun v => (c.val v).next, fun edge h heq => c.property edge h (Color.next_injective _ _ heq)⟩

/-- A nonempty raw three-coloring witness space cannot have just two
witnesses: rotating colors supplies three distinct witnesses. -/
theorem no_bool_equiv_colorings {V : Type} (v : V) (edges : List (V × V)) :
    ¬Nonempty (WitnessEquiv Bool {c : V → Color // Proper edges c}) := by
  rintro ⟨e⟩
  let a := e.encode false
  let b := rotate a
  let c := rotate b
  have hab : a ≠ b := by
    intro h
    have hv := congrArg (fun w => w.val v) h
    exact (Color.next_ne (a.val v)) hv.symm
  have hac : a ≠ c := by
    intro h
    have hv := congrArg (fun w => w.val v) h
    exact (Color.next_next_ne (a.val v)) hv.symm
  have hbc : b ≠ c := by
    intro h
    have hv := congrArg (fun w => w.val v) h
    exact (Color.next_ne (b.val v)) hv.symm
  have inj (x y : {c : V → Color // Proper edges c}) (h : e.decode x = e.decode y) : x = y := by
    have h' := congrArg e.encode h
    simpa only [e.encode_decode] using h'
  have dab : e.decode a ≠ e.decode b := fun h => hab (inj _ _ h)
  have dac : e.decode a ≠ e.decode c := fun h => hac (inj _ _ h)
  have dbc : e.decode b ≠ e.decode c := fun h => hbc (inj _ _ h)
  cases ha : e.decode a <;> cases hb : e.decode b <;> cases hc : e.decode c <;>
    simp_all

/-- Empty vertex types have one coloring, so they cannot have two either. -/
theorem no_bool_equiv_empty_colorings {V : Type} (empty : ∀ _ : V, False)
    (edges : List (V × V)) :
    ¬Nonempty (WitnessEquiv Bool {c : V → Color // Proper edges c}) := by
  rintro ⟨e⟩
  have same : e.encode false = e.encode true := by
    apply Subtype.ext
    funext v
    exact (empty v).elim
  have : false = true := e.encode_injective same
  cases this

theorem no_bool_equiv_raw_three {V : Type} (edges : List (V × V)) :
    ¬Nonempty (WitnessEquiv Bool {c : V → Color // Proper edges c}) := by
  cases Classical.em (Nonempty V) with
  | inl h =>
    obtain ⟨v⟩ := h
    exact no_bool_equiv_colorings v edges
  | inr h => exact no_bool_equiv_empty_colorings (fun v => h ⟨v⟩) edges

def xorSat (w : Bool × Bool) : Prop :=
  (w.1 || w.2) = true ∧ (!w.1 || !w.2) = true

/-- Models of the explicit two-clause formula (x or y) and (not x or not y). -/
def xorModels : WitnessEquiv Bool {w : Bool × Bool // xorSat w} where
  encode b := ⟨(b,!b), by cases b <;> simp [xorSat]⟩
  decode w := w.val.1
  decode_encode _ := rfl
  encode_decode w := by
    apply Subtype.ext
    rcases w with ⟨⟨a,b⟩,h⟩
    unfold xorSat at h
    cases a <;> cases b
    · exact Bool.noConfusion h.1
    · rfl
    · rfl
    · exact Bool.noConfusion h.2

/-- Therefore no raw labeled three-coloring instance can be a parsimonious
target of even this one SAT formula, irrespective of gadget construction. -/
theorem no_xor_equiv_raw_three {V : Type} (edges : List (V × V)) :
    ¬Nonempty (WitnessEquiv {w : Bool × Bool // xorSat w} {c : V → Color // Proper edges c}) := by
  rintro ⟨e⟩
  exact no_bool_equiv_raw_three edges ⟨xorModels.trans e⟩

end NPFormal
