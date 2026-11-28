import NPFormal.MajorityClosure
import NPFormal.CNFFreeBit
import NPFormal.FiniteCNF
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CountedFibers
open GadgetSubstitution MajorityClosure

theorem assignment_eq_iff {n : Nat} (a c : Fin n → Bool) :
    a=c ↔ BitCodes.encode n a=BitCodes.encode n c := by
  constructor
  · intro same;rw [same]
  · intro same
    exact (BitCodes.decode_encode n a).symm.trans
      ((congrArg (TemplateBridge.world n) same).trans (BitCodes.decode_encode n c))

def predicate {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) (target : Fin n → Bool) : Bool :=
  evaluate .cnf rows target && decide (project retain target=source)

theorem predicate_iff {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) (target : Fin n → Bool) :
    predicate rows retain source target=true ↔
      evaluate .cnf rows target=true ∧ project retain target=source := by
  simp [predicate]

def Models {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) := {target : Fin n → Bool // predicate rows retain source target=true}

def enumeration {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) : Enumeration (Models rows retain source) :=
  FiniteModels.filterEnumeration (CanonicalColumns.columns n) (predicate rows retain source)

theorem enumeration_length {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) : (enumeration rows retain source).values.length=fiberCount rows retain source :=
  FiniteModels.filterEnumeration_length _ _

theorem count_of_equiv {A : Type} {b n : Nat} (rows : Formula (Fin n))
    (retain : Fin b → Fin n) (source : Fin b → Bool)
    (equiv : WitnessEquiv A (Models rows retain source)) (inputs : Enumeration A) :
    fiberCount rows retain source=inputs.values.length := by
  classical
  letI : BEq (Models rows retain source) := ⟨fun a c => decide (a=c)⟩
  letI : LawfulBEq (Models rows retain source) :=
    {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  exact (enumeration_length rows retain source).symm.trans
    (witness_count_eq equiv inputs (enumeration rows retain source)).symm

/-- A unique actual completion for each valid boundary gives exact fibers. -/
theorem counted_unique {b n : Nat} (relation : (Fin b → Bool) → Prop)
    (rows : Formula (Fin n)) (retain : Fin b → Fin n) (complete : (Fin b → Bool) → (Fin n → Bool))
    (sound : ∀ target, evaluate .cnf rows target=true → relation (project retain target))
    (accepted : ∀ source, relation source → evaluate .cnf rows (complete source)=true)
    (retained : ∀ source, relation source → project retain (complete source)=source)
    (unique : ∀ target, evaluate .cnf rows target=true → target=complete (project retain target)) :
    Counted relation rows retain 1 := by
  classical
  constructor
  · intro source valid
    let e : WitnessEquiv Unit (Models rows retain source) :=
      {encode := fun _ => ⟨complete source,(predicate_iff _ _ _ _).mpr ⟨accepted source valid,retained source valid⟩⟩
       decode := fun _ => ()
       decode_encode := fun _ => rfl
       encode_decode := by
         intro target
         apply Subtype.ext
         have facts := (predicate_iff _ _ _ _).mp target.property
         exact ((unique target.val facts.1).trans (congrArg complete facts.2)).symm}
    exact count_of_equiv rows retain source e ⟨[()],by simp,by intro a;cases a;simp⟩
  · intro source invalid
    apply Nat.eq_zero_of_not_pos
    intro positive
    obtain ⟨target,truth,same⟩ := (fiberCount_positive rows retain source).mp positive
    exact invalid (same ▸ sound target truth)

def padRetain {b n : Nat} (retain : Fin b → Fin n) : Fin b → Fin (n+1) :=
  fun i => (retain i).castSucc

theorem pad_project {b n : Nat} (retain : Fin b → Fin n) (w : Fin n → Bool) (tag : Bool) :
    project (padRetain retain) (Fin.lastCases tag w)=project retain w := by
  funext i
  simp [project,padRetain]

theorem restore {n : Nat} (w : Fin (n+1) → Bool) :
    Fin.lastCases (w (Fin.last n)) (fun i : Fin n => w i.castSucc)=w := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

def paddedWitnesses {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) :
    WitnessEquiv ((Models rows retain source) × Bool)
      (Models (CNFFreeBit.rows rows) (padRetain retain) source) where
  encode pair := ⟨Fin.lastCases pair.2 pair.1.val,by
    have facts := (predicate_iff _ _ _ _).mp pair.1.property
    apply (predicate_iff _ _ _ _).mpr
    exact ⟨(CNFFreeBit.semantics rows pair.1.val pair.2).trans facts.1,
      (pad_project retain pair.1.val pair.2).trans facts.2⟩⟩
  decode target :=
    (⟨fun i : Fin n => target.val i.castSucc,by
       have facts := (predicate_iff _ _ _ _).mp target.property
       apply (predicate_iff _ _ _ _).mpr
       constructor
       · have same := CNFFreeBit.semantics rows (fun i : Fin n => target.val i.castSucc) (target.val (Fin.last n))
         rw [restore] at same
         exact same.symm.trans facts.1
       · exact facts.2⟩,target.val (Fin.last n))
  decode_encode pair := by
    apply Prod.ext
    · apply Subtype.ext;funext i;simp
    · simp
  encode_decode target := Subtype.ext (restore target.val)

theorem padded_count {b n : Nat} (rows : Formula (Fin n)) (retain : Fin b → Fin n)
    (source : Fin b → Bool) :
    fiberCount (CNFFreeBit.rows rows) (padRetain retain) source=fiberCount rows retain source*2 := by
  have count := count_of_equiv (CNFFreeBit.rows rows) (padRetain retain) source
    (paddedWitnesses rows retain source)
    ((enumeration rows retain source).product BooleanGadgets.boolEnumeration)
  simpa only [Enumeration.product_length,enumeration_length,BooleanGadgets.boolEnumeration,
    List.length_cons,List.length_nil] using count

theorem padded_counted {b n : Nat} (relation : (Fin b → Bool) → Prop)
    (rows : Formula (Fin n)) (retain : Fin b → Fin n) (q : Nat)
    (counted : Counted relation rows retain q) :
    Counted relation (CNFFreeBit.rows rows) (padRetain retain) (q*2) := by
  constructor
  · intro source valid;rw [padded_count,counted.1 source valid]
  · intro source invalid;rw [padded_count,counted.2 source invalid,Nat.zero_mul]

def reindexRetain {b n N : Nat} (e : WitnessEquiv (Fin n) (Fin N)) (retain : Fin b → Fin n) :
    Fin b → Fin N := fun i => e.encode (retain i)

/-- Reordering actual coordinates transports each complete boundary fiber. -/
def reindexedWitnesses {b n N : Nat} (e : WitnessEquiv (Fin n) (Fin N))
    (rows : Formula (Fin n)) (retain : Fin b → Fin n) (source : Fin b → Bool) :
    WitnessEquiv (Models rows retain source)
      (Models (FiniteCNF.reindex e rows) (reindexRetain e retain) source) where
  encode target := ⟨(FiniteCNF.assignments e).encode target.val,by
    have facts := (predicate_iff _ _ _ _).mp target.property
    apply (predicate_iff _ _ _ _).mpr
    constructor
    · exact (FiniteCNF.reindex_semantics e rows target.val).trans facts.1
    · have same : project (reindexRetain e retain) ((FiniteCNF.assignments e).encode target.val)=
          project retain target.val := by
        funext i
        exact congrArg target.val (e.decode_encode (retain i))
      exact same.trans facts.2⟩
  decode target := ⟨(FiniteCNF.assignments e).decode target.val,by
    have facts := (predicate_iff _ _ _ _).mp target.property
    apply (predicate_iff _ _ _ _).mpr
    constructor
    · have same := FiniteCNF.reindex_semantics e rows ((FiniteCNF.assignments e).decode target.val)
      rw [(FiniteCNF.assignments e).encode_decode] at same
      exact same.symm.trans facts.1
    · exact facts.2⟩
  decode_encode target := Subtype.ext ((FiniteCNF.assignments e).decode_encode target.val)
  encode_decode target := Subtype.ext ((FiniteCNF.assignments e).encode_decode target.val)

theorem reindexed_count {b n N : Nat} (e : WitnessEquiv (Fin n) (Fin N))
    (rows : Formula (Fin n)) (retain : Fin b → Fin n) (source : Fin b → Bool) :
    fiberCount (FiniteCNF.reindex e rows) (reindexRetain e retain) source=fiberCount rows retain source :=
  (count_of_equiv (FiniteCNF.reindex e rows) (reindexRetain e retain) source
    (reindexedWitnesses e rows retain source) (enumeration rows retain source)).trans
    (enumeration_length rows retain source)

theorem reindexed_counted {b n N : Nat} (relation : (Fin b → Bool) → Prop)
    (e : WitnessEquiv (Fin n) (Fin N)) (rows : Formula (Fin n)) (retain : Fin b → Fin n) (q : Nat)
    (counted : Counted relation rows retain q) :
    Counted relation (FiniteCNF.reindex e rows) (reindexRetain e retain) q := by
  constructor
  · intro source valid;rw [reindexed_count,counted.1 source valid]
  · intro source invalid;rw [reindexed_count,counted.2 source invalid]

end NPFormal.CountedFibers
