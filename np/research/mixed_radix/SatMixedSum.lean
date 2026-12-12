import MixedSelectedSums
import NPFormal.Numeric.SatSubsetSum
import NPFormal.Numeric.CachedNumeric
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatMixedSum
open PositionalDigits SatDigitWitnesses
open SatSubsetSum (m Digit digitIndex)

abbrev widthAt (p : CNF) (j : Fin (m p)) : Nat := (p.clauses.get j).length
abbrev slackAt (p : CNF) (j : Fin (m p)) : Nat := slackBits (widthAt p j)
abbrev Item (p : CNF) := (Fin p.n × Bool) ⊕ (Σ j : Fin (m p), Fin (slackAt p j))
abbrev Layout (p : CNF) := Choice p × ((j : Fin (m p)) → Fin (slackAt p j) → Bool)

def itemEnumeration (p : CNF) : Enumeration (Item p) :=
  ((finEnumeration p.n).product BooleanGadgets.boolEnumeration).sum
    (OrderedIncidenceCounts.sigmaEnumeration (finEnumeration (m p)) (fun j => finEnumeration (slackAt p j)))

def size (p : CNF) : Nat := (itemEnumeration p).values.length

theorem size_formula (p : CNF) :
    size p=p.n*2+(p.clauses.map (fun row => slackBits row.length)).sum := by
  simp only [size,itemEnumeration,Enumeration.sum_length,Enumeration.product_length,
    OrderedIncidenceCounts.sigma_length,finEnumeration,List.length_finRange,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil]
  rw [List.finRange,List.map_ofFn]
  change p.n*2+(List.ofFn ((fun row : List (Literal p.n) => slackBits row.length) ∘ p.clauses.get)).sum=_
  have rows : List.ofFn p.clauses.get=p.clauses := List.ofFn_getElem
  rw [← List.map_ofFn,rows]

def itemIndex (p : CNF) : WitnessEquiv (Item p) (Fin (size p)) :=
  MixedSelectedSums.orderedIndex (itemEnumeration p)

def readLayout (p : CNF) (w : Fin (size p) → Bool) : Layout p :=
  (fun i side => w ((itemIndex p).encode (.inl (i,side))),
   fun j bit => w ((itemIndex p).encode (.inr ⟨j,bit⟩)))

def flatLayout (p : CNF) (w : Layout p) (i : Fin (size p)) : Bool :=
  match (itemIndex p).decode i with
  | .inl (v,side) => w.1 v side
  | .inr ⟨j,bit⟩ => w.2 j bit

def layoutEquiv (p : CNF) : WitnessEquiv (Layout p) (Fin (size p) → Bool) where
  encode := flatLayout p
  decode := readLayout p
  decode_encode w := by
    apply Prod.ext <;> funext i b <;> simp [readLayout,flatLayout,(itemIndex p).decode_encode]
  encode_decode w := by
    funext i
    unfold flatLayout readLayout
    split <;> rename_i h <;> change w ((itemIndex p).encode _) = w i <;>
      rw [← h, (itemIndex p).encode_decode]

def radix (p : CNF) : Digit p → Nat
  | .inl j => MixedRadix.clauseRadix (widthAt p j)
  | .inr _ => 3

def targetDigit (p : CNF) : Digit p → Nat
  | .inl j => cap (widthAt p j)
  | .inr _ => 1

def occurrence (p : CNF) (j : Fin (m p)) (v : Item p) : Nat :=
  (p.clauses.get j).countP (fun l => decide ((Sum.inl (l.index,l.positive) : Item p)=v))

def slackWeight (p : CNF) (j : Fin (m p)) : Item p → Nat
  | .inl _ => 0
  | .inr ⟨i,bit⟩ => if i=j then 2^bit.val else 0

def choiceWeight (p : CNF) (i : Fin p.n) (v : Item p) : Nat :=
  (if v=Sum.inl (i,false) then 1 else 0)+(if v=Sum.inl (i,true) then 1 else 0)

def digits (p : CNF) (v : Item p) : Digit p → Nat
  | .inl j => occurrence p j v + slackWeight p j v
  | .inr i => choiceWeight p i v

def itemValue (p : CNF) (v : Item p) : Nat :=
  MixedRadix.value (radix p ∘ (digitIndex p).decode) (digits p v ∘ (digitIndex p).decode)

def target (p : CNF) : Nat :=
  MixedRadix.value (radix p ∘ (digitIndex p).decode) (targetDigit p ∘ (digitIndex p).decode)

def output (p : CNF) : NumericILP.SumInstance :=
  SumFields.pack (itemValue p ∘ (itemIndex p).decode) (target p)

def digitTotal (p : CNF) (w : Fin (size p) → Bool) (j : Digit p) : Nat :=
  PartitionCore.weight (fun i => digits p ((itemIndex p).decode i) j) w

theorem choice_digit (p : CNF) (w : Fin (size p) → Bool) (i : Fin p.n) :
    digitTotal p w (.inr i) = choiceCount ((readLayout p w).1 i) := by
  unfold digitTotal
  rw [SelectedSums.reindex (itemIndex p) (itemEnumeration p) (fun v => digits p v (.inr i))]
  simp only [digits,choiceWeight,SelectedSums.add,SelectedSums.point _ (itemEnumeration p).nodup,
    (itemEnumeration p).complete,true_and,choiceCount,readLayout] <;> rfl

theorem clause_digit (p : CNF) (w : Fin (size p) → Bool) (j : Fin (m p)) :
    digitTotal p w (.inl j) = selectedCount p j (readLayout p w).1 +
      BitCodes.encode (slackAt p j) ((readLayout p w).2 j) := by
  unfold digitTotal
  rw [SelectedSums.reindex (itemIndex p) (itemEnumeration p) (fun v => digits p v (.inl j))]
  simp only [digits,SelectedSums.add]
  have counted := SelectedSums.occurrences (itemEnumeration p) (p.clauses.get j)
    (fun l => (Sum.inl (l.index,l.positive) : Item p)) (fun v => w ((itemIndex p).encode v))
  change LinearPairs.naturalValue (itemEnumeration p).values (occurrence p j)
    (fun v => w ((itemIndex p).encode v)) = selectedCount p j (readLayout p w).1 at counted
  rw [counted]
  apply congrArg (selectedCount p j (readLayout p w).1 + ·)
  unfold itemEnumeration Enumeration.sum
  rw [SelectedSums.appended,SelectedSums.mapped,SelectedSums.mapped]
  simp only [Function.comp_def,slackWeight,SelectedSums.zeroes,Nat.zero_add]
  exact (MixedSelectedSums.fiber (finEnumeration (m p)) (fun i => finEnumeration (slackAt p i))
    j (fun _ bit => 2^bit.val) (fun x => w ((itemIndex p).encode (.inr x)))).trans
      (SelectedSums.binary _)

theorem target_fits (p : CNF) (j : Digit p) : targetDigit p j<radix p j := by
  cases j with
  | inl j => exact MixedRadix.target_fits _
  | inr i => change 1<3; decide

theorem digit_fits (p : CNF) (w : Fin (size p) → Bool) (j : Digit p) : digitTotal p w j<radix p j := by
  cases j with
  | inl j =>
    rw [clause_digit]
    exact MixedRadix.sum_fits _ _ _ List.countP_le_length (BitCodes.encode_lt _ _)
  | inr i =>
    rw [choice_digit]
    change choiceCount _<3
    unfold choiceCount
    split <;> split <;> decide

def holds (p : CNF) (w : Layout p) : Prop :=
  (∀ i,choiceCount (w.1 i)=1) ∧
    ∀ j,selectedCount p j w.1 + BitCodes.encode (slackAt p j) (w.2 j)=cap (widthAt p j)

theorem accepted_iff (p : CNF) (w : Fin (size p) → Bool) :
    NumericILP.sumTruth (output p) w=true ↔ holds p (readLayout p w) := by
  change decide (PartitionCore.weight (itemValue p ∘ (itemIndex p).decode) w=target p)=true ↔ _
  rw [decide_eq_true_eq]
  unfold itemValue target
  simp only [Function.comp_def]
  rw [MixedSelectedSums.weight _ (fun i j => digits p ((itemIndex p).decode i) ((digitIndex p).decode j))]
  let r := radix p ∘ (digitIndex p).decode
  let left := digitTotal p w ∘ (digitIndex p).decode
  let right := targetDigit p ∘ (digitIndex p).decode
  change MixedRadix.value r left=MixedRadix.value r right ↔ _
  constructor
  · intro same
    have all := MixedRadix.injective r left right (fun j => Nat.zero_lt_of_lt (target_fits p _))
      (fun j => digit_fits p w _) (fun j => target_fits p _) same
    have matchDigit (j : Digit p) : digitTotal p w j=targetDigit p j := by
      simpa [left,right,(digitIndex p).decode_encode] using congrFun all ((digitIndex p).encode j)
    exact ⟨fun i => (choice_digit p w i).symm.trans (matchDigit (.inr i)),
      fun j => (clause_digit p w j).symm.trans (matchDigit (.inl j))⟩
  · intro good
    have all : left=right := by
      funext j
      change digitTotal p w ((digitIndex p).decode j)=targetDigit p ((digitIndex p).decode j)
      cases (digitIndex p).decode j with
      | inl i => exact (clause_digit p w i).trans (good.2 i)
      | inr i => exact (choice_digit p w i).trans (good.1 i)
    rw [all]

def layout (p : CNF) (a : Solutions satProblem p) : Layout p :=
  (fun i => oneHot (a.val i), fun j =>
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
    exact (slack_iff _ (Nat.le_trans List.countP_le_length (cap_bound (widthAt p j))) _).mpr
      ⟨(satisfied_iff p w).mp a.property j,rfl⟩

theorem accepted_satisfies (p : CNF) (w : Layout p) (valid : holds p w) :
    p.Satisfied (assignment w.1) := by
  apply (satisfied_iff p _).mpr
  intro j
  have h := valid.2 j
  rw [identify_choices p w.1 valid.1,selected_oneHot] at h
  exact ((slack_iff _ (Nat.le_trans List.countP_le_length (cap_bound (widthAt p j))) _).mp h).choose

def layoutWitnesses (p : CNF) : WitnessEquiv (Solutions satProblem p) {w : Layout p // holds p w} where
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
      rw [identify_choices p w.val.1 w.property.1,selected_oneHot] at h
      obtain ⟨_, same⟩ := (slack_iff _
        (Nat.le_trans List.countP_le_length (cap_bound (widthAt p j))) _).mp h
      exact same.symm

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p)
    (Solutions NumericILP.sumProblem (output p)) :=
  (layoutWitnesses p).trans ((layoutEquiv p).restrict _ _ (fun w => by
    change holds p w ↔ NumericILP.sumTruth (output p) ((layoutEquiv p).encode w)=true
    rw [accepted_iff]
    change holds p w ↔ holds p ((layoutEquiv p).decode ((layoutEquiv p).encode w))
    rw [(layoutEquiv p).decode_encode]))

def reduction : ParsimoniousReduction satProblem NumericILP.sumProblem where
  map p := CachedNumeric.sum (output p)
  witnesses p := (witnesses p).trans (CachedNumeric.sumWitnesses (output p))

end NPFormal.SatMixedSum
