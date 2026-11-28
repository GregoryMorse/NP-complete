import NPFormal.NumericILP
import NPFormal.InvolutionNormalization
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PartitionCore

def weight {n : Nat} (items : Fin n → Nat) (w : Fin n → Bool) : Nat :=
  LinearPairs.naturalValue (List.finRange n) items w

def mass {n : Nat} (items : Fin n → Nat) : Nat :=
  ((List.finRange n).map items).sum

def firstFalse : {n : Nat} → (Fin n → Bool) → Bool
  | 0,_ => true
  | _+1,w => !(w 0)

def raw {n : Nat} (items : Fin n → Nat) (w : Fin n → Bool) : Bool :=
  decide (2*weight items w=mass items)

def truth {n : Nat} (items : Fin n → Nat) (w : Fin n → Bool) : Bool :=
  firstFalse w && raw items w

abbrev RawModel {n : Nat} (items : Fin n → Nat) := {w : Fin n → Bool // raw items w=true}
abbrev Model {n : Nat} (items : Fin n → Nat) := {w : Fin n → Bool // truth items w=true}

def complement {n : Nat} (w : Fin n → Bool) : Fin n → Bool := fun i => !(w i)

theorem complement_involutive {n : Nat} (w : Fin n → Bool) : complement (complement w)=w := by
  funext i
  simp [complement]

theorem complement_weight {n : Nat} (items : Fin n → Nat) (w : Fin n → Bool) :
    weight items w+weight items (complement w)=mass items := by
  have general (xs : List (Fin n)) :
      LinearPairs.naturalValue xs items w+LinearPairs.naturalValue xs items (complement w)=
        (xs.map items).sum := by
    induction xs with
    | nil => rfl
    | cons i rest ih =>
      cases value : w i <;> simp [LinearPairs.naturalValue,complement,value] at ih ⊢ <;> omega
  exact general (List.finRange n)

theorem raw_complement {n : Nat} (items : Fin n → Nat) (w : Fin n → Bool) :
    raw items (complement w)=raw items w := by
  have total := complement_weight items w
  apply Bool.eq_iff_iff.mpr
  simp only [raw,decide_eq_true_eq]
  omega

theorem truth_iff {n : Nat} (items : Fin (n+1) → Nat) (w : Fin (n+1) → Bool) :
    truth items w=true ↔ w 0=false ∧ 2*weight items w=mass items := by
  simp [truth,firstFalse,raw]

def rawFlip {n : Nat} (items : Fin n → Nat) (w : RawModel items) : RawModel items :=
  ⟨complement w.val,by rw [raw_complement];exact w.property⟩

theorem rawFlip_involutive {n : Nat} (items : Fin n → Nat) (w : RawModel items) :
    rawFlip items (rawFlip items w)=w := Subtype.ext (complement_involutive w.val)

theorem canonical_toggle {n : Nat} (items : Fin (n+1) → Nat) (w : RawModel items) :
    (rawFlip items w).val 0=false ↔ ¬w.val 0=false := by
  cases value : w.val 0 <;> simp [rawFlip,complement,value]

def canonicalWitnesses {n : Nat} (items : Fin (n+1) → Nat) :
    WitnessEquiv {w : RawModel items // w.val 0=false} (Model items) where
  encode w := ⟨w.val.val,by simp [truth,firstFalse,w.property,w.val.property]⟩
  decode w := by
    have parts : firstFalse w.val=true ∧ raw items w.val=true := by
      simpa only [truth,Bool.and_eq_true] using w.property
    exact ⟨⟨w.val,parts.2⟩,by simpa [firstFalse] using parts.1⟩
  decode_encode _ := by apply Subtype.ext;apply Subtype.ext;rfl
  encode_decode _ := by apply Subtype.ext;rfl

def phaseWitnesses {n : Nat} (items : Fin (n+1) → Nat) :
    WitnessEquiv (Model items × Bool) (RawModel items) :=
  ((InvolutionNormalization.witnesses (rawFlip items) (rawFlip_involutive items)
    (fun w => w.val 0=false) (canonical_toggle items)).trans
      ((canonicalWitnesses items).product (WitnessEquiv.refl Bool))).symm

theorem count_of_equiv {A : Type} {n : Nat} (predicate : (Fin n → Bool) → Bool)
    (e : WitnessEquiv A {w : Fin n → Bool // predicate w=true}) (inputs : Enumeration A) :
    CountCubes.count predicate=inputs.values.length := by
  classical
  letI : BEq {w : Fin n → Bool // predicate w=true} := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq {w : Fin n → Bool // predicate w=true} :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have counted := witness_count_eq e inputs
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) predicate)
  simpa only [FiniteModels.filterEnumeration_length,CountCubes.count] using counted.symm

theorem raw_count {n : Nat} (items : Fin (n+1) → Nat) :
    CountCubes.count (raw items)=CountCubes.count (truth items)*2 := by
  have counted := count_of_equiv (raw items) (phaseWitnesses items)
    ((FiniteModels.filterEnumeration (CanonicalColumns.columns (n+1)) (truth items)).product
      BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,FiniteModels.filterEnumeration_length,CountCubes.count,
    BooleanGadgets.boolEnumeration,List.length_cons,List.length_nil] using counted

theorem raw_count_division {n : Nat} (items : Fin (n+1) → Nat) :
    CountCubes.count (raw items)/2=CountCubes.count (truth items) := by rw [raw_count];omega

theorem empty_counts (items : Fin 0 → Nat) :
    CountCubes.count (raw items)=1 ∧ CountCubes.count (truth items)=1 := by
  simp [CountCubes.count,CanonicalColumns.columns,raw,truth,firstFalse,weight,mass,
    LinearPairs.naturalValue]

theorem odd_rejects {n : Nat} (items : Fin n → Nat) (odd : mass items%2=1)
    (w : Fin n → Bool) : truth items w≠true := by
  intro good
  have parts : firstFalse w=true ∧ raw items w=true := by
    simpa only [truth,Bool.and_eq_true] using good
  have same := of_decide_eq_true parts.2
  change 2*weight items w=mass items at same
  omega

theorem weight_cons {n : Nat} (items : Fin (n+1) → Nat) (head : Bool) (tail : Fin n → Bool) :
    weight items (Fin.cases head tail)=
      (if head then items 0 else 0)+weight (fun i => items i.succ) tail := by
  simp [weight,LinearPairs.naturalValue,List.finRange_succ,List.map_map,Function.comp_def]
  rfl

theorem drop_weight {n : Nat} (items : Fin (n+1) → Nat) (w : Fin (n+1) → Bool)
    (head : w 0=false) : weight items w=weight (fun i => items i.succ) (fun i => w i.succ) := by
  have reconstruction : Fin.cases false (fun i => w i.succ)=w := by
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact head.symm
  rw [← reconstruction,weight_cons]
  simp

def tailTruth {n : Nat} (items : Fin (n+1) → Nat) (w : Fin n → Bool) : Bool :=
  decide (weight (fun i => items i.succ) w=mass items/2)

def tailWitnesses {n : Nat} (items : Fin (n+1) → Nat) (even : mass items%2=0) :
    WitnessEquiv (Model items) {w : Fin n → Bool // tailTruth items w=true} where
  encode w := ⟨fun i => w.val i.succ,by
    have source := (truth_iff items w.val).mp w.property
    rw [drop_weight items w.val source.1] at source
    apply decide_eq_true
    omega⟩
  decode w := ⟨Fin.cases false w.val,by
    apply (truth_iff items _).mpr
    refine ⟨rfl,?_⟩
    rw [weight_cons]
    have target := of_decide_eq_true w.property
    change weight (fun i => items i.succ) w.val=mass items/2 at target
    simp only [Bool.false_eq_true,ite_false,Nat.zero_add]
    omega⟩
  decode_encode w := by
    apply Subtype.ext
    funext i
    refine Fin.cases ?_ (fun _ => rfl) i
    exact ((truth_iff items w.val).mp w.property).1.symm
  encode_decode _ := by apply Subtype.ext;rfl

theorem tail_count {n : Nat} (items : Fin (n+1) → Nat) (even : mass items%2=0) :
    CountCubes.count (tailTruth items)=CountCubes.count (truth items) := by
  have counted := count_of_equiv (tailTruth items) (tailWitnesses items even)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns (n+1)) (truth items))
  simpa only [FiniteModels.filterEnumeration_length,CountCubes.count] using counted

end NPFormal.PartitionCore
