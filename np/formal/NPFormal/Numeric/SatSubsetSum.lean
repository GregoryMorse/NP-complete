import NPFormal.Numeric.SatDigitWitnesses
import NPFormal.Numeric.SelectedSums
import NPFormal.Numeric.UnsignedRadix
import NPFormal.Numeric.SumFields
import NPFormal.FiniteCNFSlices
import NPFormal.ModelSuccessor
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SatSubsetSum
open PositionalDigits SatDigitWitnesses

abbrev m (p : CNF) := p.clauses.length
abbrev q (p : CNF) := slackBits (SatDigitWitnesses.width p)
abbrev Item (p : CNF) := (Fin p.n × Bool) ⊕ (Fin (m p) × Fin (q p))
abbrev Digit (p : CNF) := Fin (m p) ⊕ Fin p.n

def size (p : CNF) : Nat := p.n*2+m p*q p

def products (n k : Nat) : WitnessEquiv (Fin n × Fin k) (Fin (n*k)) := by
  cases k with
  | zero => exact ⟨fun a => Fin.elim0 a.2,fun a => Fin.elim0 a,
      fun a => Fin.elim0 a.2,fun a => Fin.elim0 a⟩
  | succ k => exact WitnessEquiv.finProduct n (k+1) (by omega)

private def disjoint {A B C D : Type} (e : WitnessEquiv A B) (f : WitnessEquiv C D) :
    WitnessEquiv (A ⊕ C) (B ⊕ D) where
  encode := Sum.map e.encode f.encode
  decode := Sum.map e.decode f.decode
  decode_encode x := by cases x <;> simp [Sum.map,e.decode_encode,f.decode_encode]
  encode_decode x := by cases x <;> simp [Sum.map,e.encode_decode,f.encode_decode]

def itemIndex (p : CNF) : WitnessEquiv (Item p) (Fin (size p)) :=
  (disjoint (((WitnessEquiv.refl _).product WitnessEquiv.boolFin).trans (products p.n 2))
    (products (m p) (q p))).trans (FiniteCNFSlices.variables _ _)

def digitIndex (p : CNF) : WitnessEquiv (Digit p) (Fin (m p+p.n)) :=
  FiniteCNFSlices.variables _ _

def itemEnumeration (p : CNF) : Enumeration (Item p) :=
  ((finEnumeration p.n).product BooleanGadgets.boolEnumeration).sum
    ((finEnumeration (m p)).product (finEnumeration (q p)))

def occurrence (p : CNF) (j : Fin (m p)) (v : Item p) : Nat :=
  (p.clauses.get j).countP (fun l => decide ((Sum.inl (l.index,l.positive) : Item p)=v))

def slackWeight (p : CNF) (j : Fin (m p)) : Item p → Nat
  | .inl _ => 0
  | .inr (i,bit) => if i=j then 2^bit.val else 0

def choiceWeight (p : CNF) (i : Fin p.n) (v : Item p) : Nat :=
  (if v=Sum.inl (i,false) then 1 else 0) + (if v=Sum.inl (i,true) then 1 else 0)

def digits (p : CNF) (v : Item p) : Digit p → Nat
  | .inl j => occurrence p j v + slackWeight p j v
  | .inr i => choiceWeight p i v

def targetDigit (p : CNF) : Digit p → Nat
  | .inl _ => cap (SatDigitWitnesses.width p)
  | .inr _ => 1

def itemValue (p : CNF) (v : Item p) : Nat :=
  UnsignedRadix.value (base (SatDigitWitnesses.width p)) (digits p v ∘ (digitIndex p).decode)

def target (p : CNF) : Nat :=
  UnsignedRadix.value (base (SatDigitWitnesses.width p)) (targetDigit p ∘ (digitIndex p).decode)

def output (p : CNF) : NumericILP.SumInstance :=
  SumFields.pack (itemValue p ∘ (itemIndex p).decode) (target p)

def readLayout (p : CNF) (w : Fin (size p) → Bool) : Layout p :=
  (fun i s => w ((itemIndex p).encode (.inl (i,s))),
   fun j bit => w ((itemIndex p).encode (.inr (j,bit))))

def flatLayout (p : CNF) (w : Layout p) (i : Fin (size p)) : Bool :=
  match (itemIndex p).decode i with
  | .inl (v,s) => w.1 v s
  | .inr (j,bit) => w.2 j bit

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

def digitTotal (p : CNF) (w : Fin (size p) → Bool) (j : Digit p) : Nat :=
  PartitionCore.weight (fun i => digits p ((itemIndex p).decode i) j) w

theorem choice_digit (p : CNF) (w : Fin (size p) → Bool) (i : Fin p.n) :
    digitTotal p w (.inr i) = choiceCount ((readLayout p w).1 i) := by
  unfold digitTotal
  rw [SelectedSums.reindex (itemIndex p) (itemEnumeration p) (fun v => digits p v (.inr i))]
  simp only [digits,choiceWeight,SelectedSums.add,SelectedSums.point _ (itemEnumeration p).nodup,
    (itemEnumeration p).complete, true_and,choiceCount,readLayout] <;> rfl

theorem clause_digit (p : CNF) (w : Fin (size p) → Bool) (j : Fin (m p)) :
    digitTotal p w (.inl j) = selectedCount p j (readLayout p w).1 +
      BitCodes.encode (q p) ((readLayout p w).2 j) := by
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
  exact (SelectedSums.fiber (finEnumeration (m p)) (finEnumeration (q p)) j
    (fun bit => 2^bit.val) (fun x => w ((itemIndex p).encode (.inr x)))).trans
    (SelectedSums.binary _)

theorem digit_fits (p : CNF) (w : Fin (size p) → Bool) (j : Digit p) :
    digitTotal p w j<base (SatDigitWitnesses.width p) := by
  cases j with
  | inl j =>
    rw [clause_digit]
    exact slack_sum_fits _ (selected_bound p j _) _
  | inr i =>
    rw [choice_digit]
    unfold choiceCount base
    have := Nat.le_max_left 3 (SatDigitWitnesses.width p+cap (SatDigitWitnesses.width p))
    split <;> split <;> omega

theorem target_digit_fits (p : CNF) (j : Digit p) : targetDigit p j<base (SatDigitWitnesses.width p) := by
  cases j with
  | inl _ => exact cap_fits _
  | inr _ =>
    change 1<max 3 _
    exact Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)

theorem accepted_iff (p : CNF) (w : Fin (size p) → Bool) :
    NumericILP.sumTruth (output p) w=true ↔ SatDigitWitnesses.holds p (readLayout p w) := by
  change decide (PartitionCore.weight (itemValue p ∘ (itemIndex p).decode) w=target p)=true ↔ _
  rw [decide_eq_true_eq]
  unfold itemValue target
  simp only [Function.comp_def]
  rw [UnsignedRadix.weight _ (fun i j => digits p ((itemIndex p).decode i) ((digitIndex p).decode j))]
  let left := digitTotal p w ∘ (digitIndex p).decode
  let right := targetDigit p ∘ (digitIndex p).decode
  change UnsignedRadix.value _ left=UnsignedRadix.value _ right ↔ _
  constructor
  · intro equal
    have all := UnsignedRadix.injective _ (base_positive _) left right
      (fun j => digit_fits p w _) (fun j => target_digit_fits p _) equal
    have digitMatch (j : Digit p) : digitTotal p w j=targetDigit p j := by
      have same := congrFun all ((digitIndex p).encode j)
      simpa [left,right,Function.comp_def,(digitIndex p).decode_encode] using same
    exact ⟨fun i => (choice_digit p w i).symm.trans (digitMatch (.inr i)),
      fun j => (clause_digit p w j).symm.trans (digitMatch (.inl j))⟩
  · intro h
    have all : left=right := by
      funext j
      change digitTotal p w ((digitIndex p).decode j)=targetDigit p ((digitIndex p).decode j)
      cases (digitIndex p).decode j with
      | inl i => exact (clause_digit p w i).trans (h.2 i)
      | inr i => exact (choice_digit p w i).trans (h.1 i)
    rw [all]

def witnesses (p : CNF) : WitnessEquiv (Solutions satProblem p)
    (Solutions NumericILP.sumProblem (output p)) :=
  (SatDigitWitnesses.witnesses p).trans ((layoutEquiv p).restrict _ _ (fun w => by
    change SatDigitWitnesses.holds p w ↔ NumericILP.sumTruth (output p) ((layoutEquiv p).encode w)=true
    rw [accepted_iff]
    change SatDigitWitnesses.holds p w ↔ SatDigitWitnesses.holds p ((layoutEquiv p).decode ((layoutEquiv p).encode w))
    rw [(layoutEquiv p).decode_encode]))

def reduction : ParsimoniousReduction satProblem NumericILP.sumProblem := ⟨output,witnesses⟩

end NPFormal.SatSubsetSum
