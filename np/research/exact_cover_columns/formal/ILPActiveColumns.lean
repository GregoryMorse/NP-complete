import NPFormal.ILPCountBounds
import NPFormal.SupportCompression
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ILPActiveColumns
open SupportCompression

abbrev freeSize {n : Nat} (live : Fin n → Bool) : Nat := size (fun i => !live i)

def usesOnly {n : Nat} (p : (Fin n → Bool) → Bool) (live : Fin n → Bool) : Prop :=
  ∀ a b, (∀ i,live i=true → a i=b i) → p a=p b

theorem size_eq {n : Nat} (live : Fin n → Bool) :
    size live=((List.finRange n).filter live).length :=
  FiniteModels.filterEnumeration_length _ _

theorem dimension {n : Nat} (live : Fin n → Bool) : size live+freeSize live=n := by
  rw [size_eq,show freeSize live = size (fun i => !live i) from rfl,size_eq]
  exact (CountCubes.filter_complement _ live).trans List.length_finRange

def projected {n : Nat} (p : (Fin n → Bool) → Bool) (live : Fin n → Bool)
    (a : Fin (size live) → Bool) : Bool := p (join live (a,fun _ => false))

theorem projection_truth {n : Nat} (p : (Fin n → Bool) → Bool) (live : Fin n → Bool)
    (use : usesOnly p live) (a : Fin n → Bool) : p a=projected p live (restrict live a) := by
  apply use
  intro i active
  simp [join,restrict,active,(selected live).index.decode_encode]

def countedSplit {n : Nat} (p : (Fin n → Bool) → Bool) (live : Fin n → Bool)
    (use : usesOnly p live) : WitnessEquiv {a // p a=true}
      ({b // projected p live b=true} × (Fin (freeSize live) → Bool)) :=
  ((split live).restrict _ _ (fun a => by
    change p a=true ↔ projected p live (restrict live a)=true
    rw [projection_truth p live use])).trans (peel _)

theorem counted_support {n : Nat} (p : (Fin n → Bool) → Bool) (live : Fin n → Bool)
    (use : usesOnly p live) :
    CountCubes.count p=CountCubes.count (projected p live)*2^(freeSize live) := by
  classical
  let Q := {b // projected p live b=true} × (Fin (freeSize live) → Bool)
  letI : BEq Q := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq Q := {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have counts := witness_count_eq (countedSplit p live use)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) p)
    ((FiniteModels.filterEnumeration (CanonicalColumns.columns (size live)) (projected p live)).product
      (CanonicalColumns.columns (freeSize live)))
  simpa only [Enumeration.product_length,FiniteModels.filterEnumeration_length,
    CanonicalColumns.columns_length,CountCubes.count] using counts

def rowUses {n : Nat} (row : BinaryILP.Row n) (i : Fin n) : Bool := decide (row.coefficient i≠0)

def live (p : BinaryILP.Instance) (i : Fin p.n) : Bool := p.rows.any (fun row => rowUses row i)

theorem truth_uses_only (p : BinaryILP.Instance) : usesOnly (ILPCountBounds.truth p) (live p) := by
  intro a b same
  apply Bool.eq_iff_iff.mpr
  change BinaryILP.accepts p a ↔ BinaryILP.accepts p b
  simp only [BinaryILP.accepts_iff]
  have value (r : BinaryILP.Row p.n) (member : r∈p.rows) : r.lhs a=r.lhs b := by
    apply IntegerSums.total_congr
    intro i _
    by_cases zero : r.coefficient i=0
    · simp [zero]
    · have active : live p i=true := List.any_eq_true.mpr ⟨r,member,decide_eq_true zero⟩
      rw [same i active]
  exact ⟨fun h r member => value r member ▸ h r member,
         fun h r member => (value r member).symm ▸ h r member⟩

theorem filter_or_bound {A : Type} (xs : List A) (p q : A → Bool) :
    (xs.filter (fun x => p x || q x)).length≤(xs.filter p).length+(xs.filter q).length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> simp [List.filter_cons,hp,hq] <;> omega

theorem union_nonzeros {n : Nat} (rows : List (BinaryILP.Row n)) :
    size (fun i => rows.any (fun r => rowUses r i))≤(rows.map BinaryILP.rowNonzeros).sum := by
  induction rows with
  | nil => simp [size_eq]
  | cons r rest ih =>
    rw [size_eq] at ih ⊢
    have first := filter_or_bound (List.finRange n) (rowUses r) (fun i => rest.any (fun s => rowUses s i))
    change ((List.finRange n).filter (fun i => rowUses r i || rest.any (fun s => rowUses s i))).length≤
      BinaryILP.rowNonzeros r+(rest.map BinaryILP.rowNonzeros).sum
    exact Nat.le_trans first (Nat.add_le_add_left ih _)

theorem active_le_nonzeros (p : BinaryILP.Instance) : size (live p)≤BinaryILP.nonzeros p :=
  union_nonzeros p.rows

theorem supported_models (p : BinaryILP.Instance) :
    ILPCountBounds.models p=CountCubes.count (projected (ILPCountBounds.truth p) (live p))*2^(freeSize (live p)) :=
  counted_support (ILPCountBounds.truth p) (live p) (truth_uses_only p)

theorem odd_use_all (p : BinaryILP.Instance) (odd : ILPCountBounds.models p%2=1) :
    p.n≤BinaryILP.nonzeros p := by
  have count := supported_models p
  have dims := dimension (live p)
  have uses := active_le_nonzeros p
  by_cases zero : freeSize (live p)=0
  · omega
  · have split : freeSize (live p)=(freeSize (live p)-1)+1 := by omega
    rw [count,split,Nat.pow_succ,← Nat.mul_assoc] at odd
    omega

end NPFormal.ILPActiveColumns
