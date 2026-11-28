import NPFormal.Numeric.PositionalDigits
import NPFormal.PalomarBridge
import NPFormal.UnsignedFields
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatDigitWitnesses
open PositionalDigits

def width (p : CNF) : Nat := UnsignedFields.maximum (p.clauses.map List.length)

private theorem maximum_bounds (xs : List Nat) (v : Nat) (member : v ∈ xs) :
    v ≤ UnsignedFields.maximum xs := by
  induction xs with
  | nil => simp at member
  | cons a rest ih =>
    rcases List.mem_cons.mp member with same | later
    · rw [same]
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih later) (Nat.le_max_right _ _)

theorem clause_width (p : CNF) (j : Fin p.clauses.length) : (p.clauses.get j).length ≤ width p :=
  maximum_bounds _ _ (List.mem_map.mpr ⟨_, List.get_mem _ j, rfl⟩)

abbrev Choice (p : CNF) := Fin p.n → Bool → Bool
abbrev Slack (p : CNF) := Fin p.clauses.length → Fin (slackBits (width p)) → Bool
abbrev Layout (p : CNF) := Choice p × Slack p

def assignment {p : CNF} (take : Choice p) : Fin p.n → Bool := fun i => take i true

def selectedCount (p : CNF) (j : Fin p.clauses.length) (take : Choice p) : Nat :=
  (p.clauses.get j).countP (fun lit => take lit.index lit.positive)

def satisfiedCount (p : CNF) (j : Fin p.clauses.length) (a : Fin p.n → Bool) : Nat :=
  (p.clauses.get j).countP (fun lit => lit.eval a)

theorem selected_bound (p : CNF) (j : Fin p.clauses.length) (take : Choice p) :
    selectedCount p j take ≤ width p :=
  Nat.le_trans List.countP_le_length (clause_width p j)

theorem satisfied_bound (p : CNF) (j : Fin p.clauses.length) (a : Fin p.n → Bool) :
    satisfiedCount p j a ≤ cap (width p) :=
  Nat.le_trans List.countP_le_length (Nat.le_trans (clause_width p j) (cap_bound _))

theorem satisfied_iff (p : CNF) (a : Fin p.n → Bool) :
    p.Satisfied a ↔ ∀ j, 0 < satisfiedCount p j a := by
  unfold CNF.Satisfied
  simp [satisfiedCount, clauseValues, List.any_map, Function.comp_def, List.any_eq_true]

theorem oneHot_true (b : Bool) : oneHot b true=b := by cases b <;> rfl

theorem selected_oneHot (p : CNF) (j : Fin p.clauses.length) (a : Fin p.n → Bool) :
    selectedCount p j (fun i => oneHot (a i)) = satisfiedCount p j a := by
  unfold selectedCount satisfiedCount
  congr 1
  funext lit
  cases lit with
  | mk index sign => cases sign <;> cases h : a index <;> simp [oneHot, Literal.eval, h]

theorem identify_choices (p : CNF) (take : Choice p) (valid : ∀ i, choiceCount (take i)=1) :
    take = fun i => oneHot (assignment take i) := by
  funext i
  exact (choice_iff _).mp (valid i)

def clausesHold (p : CNF) (w : Layout p) : Prop :=
  ∀ j, selectedCount p j w.1 + BitCodes.encode (slackBits (width p)) (w.2 j) = cap (width p)

def holds (p : CNF) (w : Layout p) : Prop :=
  (∀ i, choiceCount (w.1 i)=1) ∧ clausesHold p w

def layout (p : CNF) (a : Solutions satProblem p) : Layout p :=
  (fun i => oneHot (a.val i),fun j =>
    witnessSlack (satisfiedCount p j a.val) ((satisfied_iff p a.val).mp a.property j))

theorem layout_valid (p : CNF) (a : Solutions satProblem p) : holds p (layout p a) := by
  constructor
  · intro i
    change choiceCount (oneHot (a.val i))=1
    cases a.val i <;> rfl
  · intro j
    let w : Fin p.n → Bool := a.val
    change selectedCount p j (fun i => oneHot (w i)) + _ = _
    rw [selected_oneHot p j w]
    exact (slack_iff _ (satisfied_bound p j w) _).mpr
      ⟨(satisfied_iff p w).mp a.property j,rfl⟩

theorem accepted_satisfies (p : CNF) (w : Layout p) (valid : holds p w) :
    p.Satisfied (assignment w.1) := by
  apply (satisfied_iff p _).mpr
  intro j
  have equation := valid.2 j
  change selectedCount p j w.1 + BitCodes.encode _ (w.2 j) = cap (width p) at equation
  rw [identify_choices p w.1 valid.1, selected_oneHot] at equation
  exact ((slack_iff _ (satisfied_bound p j (assignment w.1)) _).mp equation).choose

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p) {w : Layout p // holds p w} where
  encode a := ⟨layout p a,layout_valid p a⟩
  decode w := ⟨assignment w.val.1,accepted_satisfies p w.val w.property⟩
  decode_encode a := by
    apply Subtype.ext
    funext i
    exact oneHot_true (a.val i)
  encode_decode w := by
    apply Subtype.ext
    apply Prod.ext
    · exact (identify_choices p w.val.1 w.property.1).symm
    · funext j
      have h := w.property.2 j
      change selectedCount p j w.val.1 + BitCodes.encode _ (w.val.2 j) = cap (width p) at h
      rw [identify_choices p w.val.1 w.property.1, selected_oneHot] at h
      obtain ⟨_, same⟩ := (slack_iff _ (satisfied_bound p j (assignment w.val.1)) _).mp h
      exact same.symm

end NPFormal.SatDigitWitnesses
