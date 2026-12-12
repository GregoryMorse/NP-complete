import DeletionTableParser
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionTableOptimum
open TightCoverBudget DeletionCliqueBudget DeletionTableLayout DeletionTableCodec

def Complete {n q p : Nat} (s : Layout n q p) : Prop :=
  ∀ t∈patternTables s,DeletionTableCNF.missing t=[]

theorem complete_output {n q p : Nat} (s : Layout n q p) (full : Complete s) :
    output s=⟨p,[]⟩ := by
  have rows (ts : List (BooleanTables.Table (Fin p)))
      (h : ∀ t∈ts,DeletionTableCNF.missing t=[]) : DeletionTableCNF.clauses ts=[] := by
    induction ts with
    | nil => rfl
    | cons t rest ih =>
      have tail := ih (fun u b => h u (List.mem_cons_of_mem _ b))
      simp only [DeletionTableCNF.clauses] at tail ⊢
      simp [h t (by simp),tail]
  change (⟨p,DeletionTableCNF.clauses (patternTables s)⟩ : CNF)=_
  rw [rows _ full]

def freeWords (p : Nat) : WitnessEquiv (Fin p → Bool) (Solutions satProblem ⟨p,[]⟩) where
  encode w := ⟨w, (PalomarBridge.satisfied_iff_all ⟨p,[]⟩ w).mpr rfl⟩
  decode w := w.val
  decode_encode _ := rfl
  encode_decode _ := rfl

def freeModels {W : Type} {n q p : Nat} {edges : Edges n} {owner : Fin n → Fin q} {s : Layout n q p}
    (cl : cliques edges owner) (ok : Checked edges owner s) (full : Complete s)
    (start : WitnessEquiv W (Solutions satProblem (TightCoverCNF.output edges owner))) :
    WitnessEquiv (Fin p → Bool) W := by
  have codec := rawWitnesses cl ok start
  rw [complete_output s full] at codec
  exact (freeWords p).trans codec.symm

theorem enumeration_capacity {W : Type} {variables : Nat} (domain : Enumeration W)
    (put : W → Fin variables → Bool) (injective : Function.Injective put) :
    domain.values.length≤2^variables := by
  let target := CanonicalColumns.columns variables
  have distinct : (domain.values.map put).Nodup := domain.nodup.map _ (fun _ _ neq eq => neq (injective eq))
  have bound := distinct.length_le_of_subset (l₂:=target.values) (fun v _ => target.complete v)
  simpa only [List.length_map,target,CanonicalColumns.columns_length] using bound

theorem product_capacity {p variables d : Nat}
    (put : ((Fin p → Bool) × Fin d) → Fin variables → Bool) (injective : Function.Injective put) :
    2^p*d≤2^variables := by
  have limit := enumeration_capacity ((CanonicalColumns.columns p).product (finEnumeration d)) put injective
  simpa only [Enumeration.product_length,CanonicalColumns.columns_length,finEnumeration,List.length_finRange]
    using limit

/-- More than half of the words on `p` bits require at least `p` declared bits
    in any exact ordinary CNF, regardless of the choice of witness codec. -/
theorem exact_dense_variables {W : Type} {p : Nat} (source : Enumeration W)
    (dense : 2^p < 2*source.values.length) (target : CNF)
    (codec : WitnessEquiv W (Solutions satProblem target)) : p≤target.n := by
  have limit := enumeration_capacity source (fun w => (codec.encode w).val)
    (fun _ _ equal => codec.encode_injective (Subtype.ext equal))
  by_cases enough : p≤target.n
  · exact enough
  · have power : 2^(target.n+1)≤2^p :=
      (Nat.pow_le_pow_iff_right (by decide : 1<2)).mpr (by omega)
    rw [Nat.pow_succ] at power
    omega

theorem strict_dense_variables {W : Type} {p d : Nat} (source : Enumeration W)
    (dense : 2^p < 2*source.values.length) (target : CNF)
    (codec : WitnessEquiv (Solutions satProblem target) (W × Fin d)) (strict : 1<d) :
    p<target.n := by
  have limit := enumeration_capacity (source.product (finEnumeration d)) (fun w => (codec.decode w).val)
    (fun _ _ equal => codec.symm.encode_injective (Subtype.ext equal))
  simp only [Enumeration.product_length,finEnumeration,List.length_finRange] at limit
  have lower : 2*source.values.length≤source.values.length*d := by
    rw [Nat.mul_comm 2]
    exact Nat.mul_le_mul_left _ (by omega)
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_lt_of_le dense (Nat.le_trans lower limit))

theorem exact_variables {W : Type} {p : Nat} (free : WitnessEquiv (Fin p → Bool) W)
    (target : CNF) (e : WitnessEquiv W (Solutions satProblem target)) : p≤target.n := by
  let codec := free.trans e
  let put := fun w : (Fin p → Bool) × Fin 1 => (codec.encode w.1).val
  have inj : Function.Injective put := by
    intro a b eq
    apply Prod.ext
    · exact codec.encode_injective (Subtype.ext eq)
    · exact Fin.ext (by have ha := a.2.isLt; have hb := b.2.isLt; omega)
  have limit := product_capacity put inj
  exact (Nat.pow_le_pow_iff_right (by decide : 1<2)).mp (by simpa using limit)

theorem strict_variables {W : Type} {p d : Nat} (free : WitnessEquiv (Fin p → Bool) W)
    (target : CNF) (e : WitnessEquiv (Solutions satProblem target) (W × Fin d)) (strict : 1<d) :
    p<target.n := by
  let put := fun w : (Fin p → Bool) × Fin d => (e.decode (free.encode w.1,w.2)).val
  have inj : Function.Injective put := by
    intro a b eq
    have same := e.symm.encode_injective (Subtype.ext eq)
    have bits : a.2=b.2 := congrArg (fun w : W × Fin d => w.2) same
    exact Prod.ext (free.encode_injective (congrArg Prod.fst same)) bits
  have limit := product_capacity put inj
  have positive : 0<2^p := Nat.pow_pos (by decide)
  have larger := Nat.mul_lt_mul_of_pos_left strict positive
  rw [Nat.mul_one] at larger
  exact (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp (Nat.lt_of_lt_of_le larger limit)

/-- The least positive strict factor is attained by one extra declared bit. -/
def doubleTag {W : Type} {p : Nat} (free : WitnessEquiv (Fin p → Bool) W) :
    WitnessEquiv (Solutions satProblem ⟨p+1,[]⟩) (W × Fin 2) :=
  let reverse : WitnessEquiv (Bool × (Fin p → Bool)) ((Fin p → Bool) × Bool) :=
    ⟨Prod.swap,Prod.swap,fun _ => rfl,fun _ => rfl⟩
  ((freeWords (p+1)).symm.trans ((CanonicalColumns.appendBit p).symm.trans reverse)).trans
    (free.product WitnessEquiv.boolFin)

theorem constant_decision {W : Type} {p : Nat} (free : WitnessEquiv (Fin p → Bool) W) :
    Nonempty W ↔ Nonempty (Solutions satProblem ⟨0,[]⟩) :=
  ⟨fun _ => ⟨(freeWords 0).encode Fin.elim0⟩,fun _ => ⟨free.encode (fun _ => false)⟩⟩

end NPFormal.DeletionTableOptimum
