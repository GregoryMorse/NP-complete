import NPFormal.CountedProjection
import NPFormal.ORFamilyBounds
import Init.Data.Nat.Coprime
set_option linter.unnecessarySimpa false
namespace NPFormal.SupportCompression
open GadgetSubstitution CountCubes

def selected {n : Nat} (p : Fin n → Bool) :=
  FiniteModels.filterEnumeration (finEnumeration n) p

abbrev size {n : Nat} (p : Fin n → Bool) := (selected p).values.length

def restrict {n : Nat} (p : Fin n → Bool) (a : Fin n → Bool) : Fin (size p) → Bool :=
  fun i => a ((selected p).index.decode i).val

def join {n : Nat} (p : Fin n → Bool)
    (b : (Fin (size p) → Bool) × (Fin (size (fun i => !p i)) → Bool)) : Fin n → Bool :=
  fun i => if h : p i=true then b.1 ((selected p).index.encode ⟨i,h⟩)
    else b.2 ((selected (fun j => !p j)).index.encode ⟨i,by simpa using h⟩)

/-- Split assignments into used coordinates and all omitted free coordinates. -/
def split {n : Nat} (p : Fin n → Bool) :
    WitnessEquiv (Fin n → Bool) ((Fin (size p) → Bool) × (Fin (size (fun i => !p i)) → Bool)) where
  encode a := (restrict p a,restrict (fun i => !p i) a)
  decode := join p
  decode_encode a := by
    funext i
    by_cases h : p i=true
    · simp [join,h,restrict,(selected p).index.decode_encode]
    · simp [join,h,restrict,(selected (fun j => !p j)).index.decode_encode]
  encode_decode b := by
    apply Prod.ext <;> funext i
    · have h:=((selected p).index.decode i).property
      simp [restrict,join,h,(selected p).index.encode_decode]
    · have h:=((selected (fun j => !p j)).index.decode i).property
      have no : p ((selected (fun j => !p j)).index.decode i).val ≠ true := by simpa using h
      simp [restrict,join,no,(selected (fun j => !p j)).index.encode_decode]

def rename {n : Nat} (p : Fin n → Bool) (nonempty : 0<size p) (i : Fin n) : Signed (Fin (size p)) :=
  ⟨if h : p i=true then (selected p).index.encode ⟨i,h⟩ else ⟨0,nonempty⟩,true⟩

def compress {n : Nat} (p : Fin n → Bool) (nonempty : 0<size p) (rows : Formula (Fin n)) :=
  substitute (rename p nonempty) rows

theorem semantics {n : Nat} (p : Fin n → Bool) (nonempty : 0<size p)
    (rows : Formula (Fin n)) (used : ∀ row ∈ rows, ∀ l ∈ row, p l.var=true) (a : Fin n → Bool) :
    evaluate .cnf (compress p nonempty rows) (restrict p a)=evaluate .cnf rows a := by
  rw [compress,evaluate_substitute]
  have each : ∀ row ∈ rows,
      rowTruth .cnf (row.map (fun l => l.eval (pullback (rename p nonempty) (restrict p a))))=
      rowTruth .cnf (row.map (fun l => l.eval a)) := by
    intro row hr
    apply congrArg (rowTruth .cnf)
    apply List.map_congr_left
    intro l hl
    have h:=used row hr l hl
    have eq : pullback (rename p nonempty) (restrict p a) l.var=a l.var := by
      simp [pullback,rename,Signed.eval,h,restrict,(selected p).index.decode_encode]
    simp [Signed.eval,eq]
  apply Bool.eq_iff_iff.mpr
  simp only [evaluate,List.all_eq_true]
  constructor
  · intro h row hr; rw [← each row hr]; exact h row hr
  · intro h row hr; rw [each row hr]; exact h row hr

def peel {A B : Type} (P : A → Prop) : WitnessEquiv {b : A × B // P b.1} ({a // P a} × B) where
  encode b := (⟨b.val.1,b.property⟩,b.val.2)
  decode b := ⟨(b.1.val,b.2),b.1.property⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def modelEquiv {n : Nat} (p : Fin n → Bool) (nonempty : 0<size p)
    (rows : Formula (Fin n)) (used : ∀ row ∈ rows, ∀ l ∈ row, p l.var=true) :
    WitnessEquiv {a // evaluate .cnf rows a=true}
      ({b // evaluate .cnf (compress p nonempty rows) b=true} × (Fin (size (fun i => !p i)) → Bool)) :=
  ((split p).restrict _ _ (fun a => by
    change evaluate .cnf rows a=true ↔ evaluate .cnf (compress p nonempty rows) (restrict p a)=true
    rw [semantics p nonempty rows used])).trans (peel _)

/-- Dropping unused variables removes exactly a power-of-two model factor. -/
theorem count_factor {n : Nat} (p : Fin n → Bool) (nonempty : 0<size p)
    (rows : Formula (Fin n)) (used : ∀ row ∈ rows, ∀ l ∈ row, p l.var=true) :
    count (evaluate .cnf rows) = count (evaluate .cnf (compress p nonempty rows)) * 2^(size (fun i => !p i)) := by
  classical
  let Q:={b : Fin (size p) → Bool // evaluate .cnf (compress p nonempty rows) b=true} × (Fin (size (fun i => !p i)) → Bool)
  letI : BEq Q := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq Q := {eq_of_beq:=of_decide_eq_true,rfl:=of_decide_eq_self_eq_true _}
  have eq:=witness_count_eq (modelEquiv p nonempty rows used)
    (FiniteModels.filterEnumeration (CanonicalColumns.columns n) (evaluate .cnf rows))
    ((FiniteModels.filterEnumeration (CanonicalColumns.columns (size p)) (evaluate .cnf (compress p nonempty rows))).product
      (CanonicalColumns.columns (size (fun i => !p i))))
  simpa only [Enumeration.product_length,FiniteModels.filterEnumeration_length,CanonicalColumns.columns_length,count] using eq

def variables {n : Nat} (rows : Formula (Fin n)) := rows.flatMap (fun row => row.map Signed.var)
def occurs {n : Nat} (rows : Formula (Fin n)) (i : Fin n) : Bool := decide (i ∈ variables rows)

theorem all_used {n : Nat} (rows : Formula (Fin n)) : ∀ row ∈ rows, ∀ l ∈ row, occurs rows l.var=true := by
  intro row hr l hl
  apply decide_eq_true
  exact List.mem_flatMap.mpr ⟨row,hr,List.mem_map.mpr ⟨l,hl,rfl⟩⟩

/-- Every coordinate of the compressed declared domain really occurs. This
    supplies full-support premises without trusting a relabeling frontend. -/
theorem compressed_covers {n : Nat} (rows : Formula (Fin n)) (ne : 0<size (occurs rows))
    (j : Fin (size (occurs rows))) :
    occurs (compress (occurs rows) ne rows) j=true := by
  let original := (selected (occurs rows)).index.decode j
  have ho : original.val ∈ variables rows := of_decide_eq_true original.property
  obtain ⟨row,hr,hi⟩ := List.mem_flatMap.mp ho
  obtain ⟨lit,hl,he⟩ := List.mem_map.mp hi
  have used := all_used rows row hr lit hl
  have index : (rename (occurs rows) ne lit.var).var=j := by
    unfold rename
    simp only [used,↓reduceDIte]
    have input : (⟨lit.var,used⟩ : {i // occurs rows i=true})=original := Subtype.ext he
    rw [input]
    exact (selected (occurs rows)).index.encode_decode j
  have same : (substLiteral (rename (occurs rows) ne) lit).var=j := by
    cases lit with
    | mk v sign => cases sign <;> simpa [substLiteral,Signed.neg] using index
  apply decide_eq_true
  apply List.mem_flatMap.mpr
  refine ⟨row.map (substLiteral (rename (occurs rows) ne)),List.mem_map.mpr ⟨row,hr,rfl⟩,?_⟩
  exact List.mem_map.mpr ⟨substLiteral (rename (occurs rows) ne) lit,List.mem_map.mpr ⟨lit,hl,rfl⟩,same⟩

theorem variables_length {n : Nat} (rows : Formula (Fin n)) : (variables rows).length=(rows.map List.length).sum := by
  induction rows with
  | nil => rfl
  | cons row rows ih => simpa [variables] using congrArg (fun v => row.length+v) ih

theorem size_le_literals {n : Nat} (rows : Formula (Fin n)) : size (occurs rows)≤ (rows.map List.length).sum := by
  have unique : ((List.finRange n).filter (occurs rows)).Nodup := (List.nodup_finRange n).filter _
  have h:=unique.length_le_of_subset (l₂:=variables rows) (by
    intro i hi
    exact of_decide_eq_true (List.mem_filter.mp hi).2)
  simpa only [size,selected,FiniteModels.filterEnumeration_length,finEnumeration,variables_length] using h

theorem literals_le_width {V : Type} {k : Nat} (rows : Formula V) (width : ∀ row ∈ rows, row.length≤ k) :
    (rows.map List.length).sum≤ k*rows.length := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have head:=width row (by simp)
    have tail:=ih (fun r hr => width r (by simp [hr]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem mersenne_coprime (k f : Nat) (positive : 0<k) : Nat.Coprime (2^k-1) (2^f) := by
  have pow : 2^k=2^(k-1)*2 := by
    have h:k-1+1=k := by omega
    calc
      2^k=2^(k-1+1) := congrArg (fun j : Nat => 2^j) h.symm
      _=2^(k-1)*2 := Nat.pow_succ 2 (k-1)
  have pos:=Nat.two_pow_pos (k-1)
  have odd : (2^k-1)%2=1 := by rw [pow]; omega
  have cop : Nat.Coprime (2^k-1) 2 := by
    change Nat.gcd (2^k-1) 2=1
    rw [Nat.gcd_comm,Nat.gcd_rec,odd]
    decide
  exact cop.pow_right f

/-- A genuinely nonconstant CNF uses at least one coordinate. -/
theorem nonempty_support {n : Nat} (rows : Formula (Fin n))
    (notzero : count (evaluate .cnf rows) ≠ 0) (notfull : count (evaluate .cnf rows) ≠ 2^n) :
    0<size (occurs rows) := by
  apply Nat.pos_of_ne_zero
  intro empty
  have allNil : ∀ row ∈ rows, row=[] := by
    intro row hr
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro l hl
    have h:=(selected (occurs rows)).complete ⟨l.var,all_used rows row hr l hl⟩
    have pos:=List.length_pos_of_mem h
    change 0<size (occurs rows) at pos
    omega
  cases rows with
  | nil =>
    apply notfull
    change ((CanonicalColumns.columns n).values.filter (fun _ => true)).length=2^n
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),CanonicalColumns.columns_length]
  | cons row rows =>
    have head:=allNil row (by simp)
    exact notzero (by simp [count,evaluate,rowTruth,head])

/-- A positive multiple of OR-k's odd count needs k+1 used coordinates,
    regardless of the total number of declared unused bits. -/
theorem mersenne_support (k n q : Nat) (large : 4≤ k) (positive : 0<q)
    (rows : Formula (Fin n)) (width : ∀ row ∈ rows, row.length≤ 3)
    (models : count (evaluate .cnf rows)=(2^k-1)*q) : k+1≤ size (occurs rows) := by
  have power : 16≤ 2^k := Nat.pow_le_pow_right (by decide : 1≤ 2) large
  have nonzero : count (evaluate .cnf rows) ≠ 0 := by
    rw [models]; exact Nat.ne_of_gt (Nat.mul_pos (by omega) positive)
  have divides : (2^k-1) ∣ count (evaluate .cnf rows) := ⟨q,models⟩
  have nonfull : count (evaluate .cnf rows) ≠ 2^n := by
    intro h
    rw [h] at divides
    have cop:=mersenne_coprime k n (by omega)
    have one : (2^k-1) ∣ 1 := by
      have h:=Nat.dvd_gcd (Nat.dvd_refl (2^k-1)) divides
      rwa [cop.gcd_eq_one] at h
    have small:=Nat.le_of_dvd (by decide : 0<1) one
    omega
  have ne:=nonempty_support rows nonzero nonfull
  have factor:=count_factor (occurs rows) ne rows (all_used rows)
  have reduced : (2^k-1) ∣ count (evaluate .cnf (compress (occurs rows) ne rows)) :=
    (mersenne_coprime k (size (fun i => !occurs rows i)) (by omega)).dvd_of_dvd_mul_right (factor ▸ divides)
  obtain ⟨r,hr⟩:=reduced
  have rpos : 0<r := by
    apply Nat.pos_of_ne_zero
    intro h
    rw [h,Nat.mul_zero] at hr
    rw [hr,Nat.zero_mul] at factor
    exact nonzero factor
  exact CNFDensity.positive_mersenne_variables k (size (occurs rows)) r large rpos
    (compress (occurs rows) ne rows) (substitution_width (rename (occurs rows) ne) rows 3 width) hr

/-- Reusable occurrence and clause lower bounds, valid for every positive factor. -/
theorem mersenne_sizes (k n q : Nat) (large : 4≤ k) (positive : 0<q)
    (rows : Formula (Fin n)) (width : ∀ row ∈ rows, row.length≤ 3)
    (models : count (evaluate .cnf rows)=(2^k-1)*q) :
    k+1≤ (rows.map List.length).sum ∧ k+1≤ 3*rows.length := by
  have used:=mersenne_support k n q large positive rows width models
  have occurrences:=size_le_literals rows
  have slots:=literals_le_width rows width
  omega

end NPFormal.SupportCompression
