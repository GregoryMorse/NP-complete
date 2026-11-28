import ILPActiveColumns
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ILPColumnCompression
open SupportCompression ILPActiveColumns

def sourceColumn {n : Nat} (keep : Fin n → Bool) (j : Fin (size keep)) : Fin n :=
  ((selected keep).index.decode j).val

theorem promoted_values {A : Type} (xs : List A) (keep : A → Bool) :
    (xs.filterMap (FiniteModels.promote keep)).map Subtype.val=xs.filter keep := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases h : keep x <;> simp [FiniteModels.promote,h,ih]

theorem source_columns {n : Nat} (keep : Fin n → Bool) :
    (List.finRange (size keep)).map (sourceColumn keep)=(List.finRange n).filter keep := by
  let entries := (selected keep).values
  calc
    _ = entries.map Subtype.val := by
      rw [List.finRange,List.map_ofFn]
      change List.ofFn (fun i : Fin entries.length => entries[i.val].val)=entries.map Subtype.val
      have rebuilt := congrArg (List.map Subtype.val) (List.ofFn_getElem (xs := entries))
      simpa only [List.map_ofFn,Function.comp_def] using rebuilt
    _ = _ := promoted_values (List.finRange n) keep

theorem total_remove_zero {A : Type} (xs : List A) (keep : A → Bool) (value : A → Int)
    (zero : ∀ i∈xs,keep i=false → value i=0) :
    IntegerSums.total (xs.filter keep) value=IntegerSums.total xs value := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have tail := ih (fun i member => zero i (by simp [member]))
    cases kept : keep x
    · have head := zero x (by simp) kept
      simpa [IntegerSums.total,List.filter_cons,kept,head] using tail
    · have equal := congrArg (fun v : Int => value x+v) tail
      simpa [IntegerSums.total,List.filter_cons,kept] using equal

theorem zero_outside (p : BinaryILP.Instance) (r : BinaryILP.Row p.n) (member : r∈p.rows)
    (i : Fin p.n) (inactive : live p i=false) : r.coefficient i=0 := by
  by_cases zero : r.coefficient i=0
  · exact zero
  · have used : live p i=true := List.any_eq_true.mpr ⟨r,member,decide_eq_true zero⟩
    rw [inactive] at used
    contradiction

def row (p : BinaryILP.Instance) (r : BinaryILP.Row p.n) : BinaryILP.Row (size (live p)) :=
  ⟨fun j => r.coefficient (sourceColumn (live p) j),r.rhs⟩

def emit (p : BinaryILP.Instance) : BinaryILP.Instance :=
  BinaryILP.pack (size (live p)) (p.rows.map (row p))

theorem row_value (p : BinaryILP.Instance) (r : BinaryILP.Row p.n) (member : r∈p.rows)
    (w : Fin (size (live p)) → Bool) (free : Fin (freeSize (live p)) → Bool) :
    (row p r).lhs w=r.lhs (join (live p) (w,free)) := by
  let keep := live p
  let full := join keep (w,free)
  let contribution := fun i => r.coefficient i*IntegerSums.bit (full i)
  have agreement : ∀ j,full (sourceColumn keep j)=w j := by
    intro j
    exact congrFun (congrArg Prod.fst ((split keep).encode_decode (w,free))) j
  have equal (j : Fin (size keep)) : (row p r).coefficient j*IntegerSums.bit (w j)=
      contribution (sourceColumn keep j) := by
    change r.coefficient (sourceColumn keep j)*IntegerSums.bit (w j)=
      r.coefficient (sourceColumn keep j)*IntegerSums.bit (full (sourceColumn keep j))
    rw [agreement]
  change IntegerSums.total (List.finRange (size keep)) _=IntegerSums.total (List.finRange p.n) contribution
  calc
    _ = IntegerSums.total (List.finRange (size keep)) (contribution ∘ sourceColumn keep) :=
      IntegerSums.total_congr _ _ _ (fun j _ => equal j)
    _ = IntegerSums.total ((List.finRange p.n).filter keep) contribution := by
      rw [← source_columns keep]
      simp [IntegerSums.total,List.map_map,Function.comp_def]
    _ = _ := total_remove_zero _ keep contribution (by
      intro i _ no
      simp [contribution,zero_outside p r member i no])

theorem truth_eq (p : BinaryILP.Instance) (w : Fin (size (live p)) → Bool)
    (free : Fin (freeSize (live p)) → Bool) :
    ILPCountBounds.truth (emit p) w=ILPCountBounds.truth p (join (live p) (w,free)) := by
  apply Bool.eq_iff_iff.mpr
  change BinaryILP.accepts (emit p) w ↔ BinaryILP.accepts p (join (live p) (w,free))
  rw [BinaryILP.accepts_iff (emit p) w, BinaryILP.accepts_iff p (join (live p) (w,free))]
  constructor
  · intro h r member
    have included : row p r∈(emit p).rows := List.mem_map.mpr ⟨r,member,rfl⟩
    have fit := h (row p r) included
    change (row p r).lhs w≤r.rhs at fit
    rw [row_value p r member w free] at fit
    exact fit
  · intro h s member
    obtain ⟨r,seen,rfl⟩ := List.mem_map.mp member
    change (row p r).lhs w≤r.rhs
    rw [row_value p r seen w free]
    exact h r seen

theorem projected_eq (p : BinaryILP.Instance) :
    projected (ILPCountBounds.truth p) (live p)=ILPCountBounds.truth (emit p) := by
  funext w
  exact (truth_eq p w (fun _ => false)).symm

theorem model_factor (p : BinaryILP.Instance) :
    ILPCountBounds.models p=ILPCountBounds.models (emit p)*2^(freeSize (live p)) := by
  calc
    _ = CountCubes.count (projected (ILPCountBounds.truth p) (live p))*2^(freeSize (live p)) :=
      supported_models p
    _ = _ := congrArg (fun f : (Fin (size (live p)) → Bool) → Bool =>
      CountCubes.count f*2^(freeSize (live p))) (projected_eq p)

def witnesses (p : BinaryILP.Instance) : WitnessEquiv (Solutions BinaryILP.problem p)
    (Solutions BinaryILP.problem (emit p) × (Fin (freeSize (live p)) → Bool)) := by
  have equiv := countedSplit (ILPCountBounds.truth p) (live p) (truth_uses_only p)
  rw [projected_eq] at equiv
  exact equiv

theorem row_nonzeros (p : BinaryILP.Instance) (r : BinaryILP.Row p.n) (member : r∈p.rows) :
    BinaryILP.rowNonzeros (row p r)=BinaryILP.rowNonzeros r := by
  let keep := live p
  have identity : (fun i => rowUses r i && keep i)=rowUses r := by
    funext i
    cases used : rowUses r i
    · simp [used]
    · have kept : keep i=true := List.any_eq_true.mpr ⟨r,member,used⟩
      simp [kept,used]
  have count := congrArg (fun xs => (xs.filter (rowUses r)).length) (source_columns keep)
  rw [List.filter_map,List.length_map,List.filter_filter,identity] at count
  exact count

theorem dimensions (p : BinaryILP.Instance) :
    (emit p).n+freeSize (live p)=p.n ∧ (emit p).rows.length=p.rows.length ∧
      BinaryILP.nonzeros (emit p)=BinaryILP.nonzeros p := by
  refine ⟨dimension (live p),List.length_map _,?_⟩
  change ((p.rows.map (row p)).map BinaryILP.rowNonzeros).sum=(p.rows.map BinaryILP.rowNonzeros).sum
  rw [List.map_map]
  exact congrArg List.sum (List.map_congr_left (fun r member => row_nonzeros p r member))

theorem field_bounds (p : BinaryILP.Instance) :
    (emit p).coefficientBits≤p.coefficientBits ∧ (emit p).rhsBits≤p.rhsBits := by
  constructor
  · apply SignedWidths.field_minimum _ _ p.coefficientPositive
    intro z member
    obtain ⟨r,hr,j,rfl⟩ := (BinaryILP.coefficient_member _ _).mp member
    obtain ⟨original,seen,rfl⟩ := List.mem_map.mp hr
    exact p.coefficientsFit original seen (sourceColumn (live p) j)
  · apply SignedWidths.field_minimum _ _ p.rhsPositive
    intro z member
    obtain ⟨r,hr,rfl⟩ := (BinaryILP.rhs_member _ _).mp member
    obtain ⟨original,seen,rfl⟩ := List.mem_map.mp hr
    exact p.rhsFit original seen

theorem payload_strict (p : BinaryILP.Instance) (someRows : 0<p.rows.length)
    (omits : 0<freeSize (live p)) : BinaryILP.payload (emit p)<BinaryILP.payload p := by
  obtain ⟨variables,rows,_⟩ := dimensions p
  obtain ⟨coefficient,rhs⟩ := field_bounds p
  have smaller : (emit p).n<p.n := by omega
  have matrixWidth := Nat.mul_le_mul_left ((emit p).n*p.rows.length) coefficient
  have strictMatrix := Nat.mul_lt_mul_of_pos_right
    (Nat.mul_lt_mul_of_pos_right smaller someRows) p.coefficientPositive
  have rhsWidth := Nat.mul_le_mul_left p.rows.length rhs
  simp only [BinaryILP.payload,rows]
  exact Nat.add_lt_add_of_lt_of_le (Nat.lt_of_le_of_lt matrixWidth strictMatrix) rhsWidth

end NPFormal.ILPColumnCompression
