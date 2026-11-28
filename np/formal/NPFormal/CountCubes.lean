import NPFormal.CanonicalColumns
set_option linter.unusedSimpArgs false
namespace NPFormal.CountCubes

def count {n : Nat} (p : (Fin n → Bool) → Bool) : Nat :=
  ((CanonicalColumns.columns n).values.filter p).length

theorem count_le {n : Nat} (p : (Fin n → Bool) → Bool) : count p ≤ 2^n := by
  have h := List.length_filter_le p (CanonicalColumns.columns n).values
  rw [CanonicalColumns.columns_length] at h
  exact h

theorem count_mono {n : Nat} (p q : (Fin n → Bool) → Bool)
    (h : ∀ a, p a = true → q a = true) : count p ≤ count q := by
  have aux (xs : List (Fin n → Bool)) : (xs.filter p).length ≤ (xs.filter q).length := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      by_cases hp : p a = true
      · have hq := h a hp
        simpa [hp,hq] using Nat.succ_le_succ ih
      · simp only [List.filter_cons,hp,ite_false]
        cases hq : q a <;> simp [hq] <;> omega
  exact aux _

theorem count_split {n : Nat} (p : (Fin (n+1) → Bool) → Bool) :
    count p = count (fun a => p (Fin.lastCases false a)) +
      count (fun a => p (Fin.lastCases true a)) := by
  simp [count,CanonicalColumns.columns,CanonicalColumns.mapEnumeration,Enumeration.map,
    Enumeration.product,BooleanGadgets.boolEnumeration,CanonicalColumns.appendBit,
    List.filter_map,List.filter_append,List.length_map,Function.comp_def]

def matchBit (r : Option Bool) (b : Bool) : Bool := match r with
  | none => true
  | some v => b == v

def agrees {n : Nat} (r : Fin n → Option Bool) (a : Fin n → Bool) : Bool :=
  (List.finRange n).all (fun i => matchBit (r i) (a i))

def free {n : Nat} (r : Fin n → Option Bool) : Nat :=
  ((List.finRange n).filter (fun i => (r i).isNone)).length

theorem agrees_split {n : Nat} (r : Fin (n+1) → Option Bool) (b : Bool) (a : Fin n → Bool) :
    agrees r (Fin.lastCases b a) = (agrees (fun i => r i.castSucc) a && matchBit (r (Fin.last n)) b) := by
  simp [agrees,List.finRange_succ_last,List.all_map,Function.comp_def]

theorem free_split {n : Nat} (r : Fin (n+1) → Option Bool) :
    free r = free (fun i => r i.castSucc) + if (r (Fin.last n)).isNone then 1 else 0 := by
  cases hr : r (Fin.last n) <;> simp [free,List.finRange_succ_last,List.filter_map,List.filter_append,List.length_map,Function.comp_def,hr]

@[simp] theorem count_false (n : Nat) : count (fun _ : Fin n → Bool => false) = 0 := by simp [count]

/-- Every partial Boolean assignment has exactly one free choice per unpinned bit. -/
theorem count_agrees (n : Nat) (r : Fin n → Option Bool) : count (agrees r) = 2^(free r) := by
  induction n with
  | zero => simp [count,agrees,free,CanonicalColumns.columns]
  | succ n ih =>
    rw [count_split]
    simp only [agrees_split]
    cases hr : r (Fin.last n) with
    | none =>
      simp only [matchBit,hr,Bool.and_true]
      rw [ih,free_split,hr]
      simp [Nat.pow_succ,Nat.mul_two]
    | some b =>
      cases b <;> simp [matchBit,hr,ih,free_split]

theorem filter_complement {A : Type} (xs : List A) (p : A → Bool) :
    (xs.filter p).length + (xs.filter (fun a => !p a)).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : p a <;> simp [h] at * <;> omega

theorem count_complement {n : Nat} (p : (Fin n → Bool) → Bool) :
    count p + count (fun a => !p a) = 2^n := by
  exact (filter_complement _ _).trans (CanonicalColumns.columns_length n)

def required {n : Nat} (r : Fin n → Option Bool) : Nat :=
  ((List.finRange n).filter (fun i => (r i).isSome)).length

theorem free_required {n : Nat} (r : Fin n → Option Bool) : free r + required r = n := by
  have h := filter_complement (List.finRange n) (fun i => (r i).isNone)
  have same : (fun i => !(r i).isNone) = (fun i => (r i).isSome) := by
    funext i; cases r i <;> rfl
  rw [same] at h
  simpa [free,required] using h


/-- Inclusion-exclusion with natural counts, avoiding truncated subtraction. -/
theorem inclusion_three_list {A : Type} (xs : List A) (p q r : A → Bool) :
    (xs.filter (fun a => !p a && !q a && !r a)).length + (xs.filter p).length +
      (xs.filter q).length + (xs.filter r).length + (xs.filter (fun a => p a && q a && r a)).length =
    xs.length + (xs.filter (fun a => p a && q a)).length +
      (xs.filter (fun a => p a && r a)).length + (xs.filter (fun a => q a && r a)).length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases hp : p a <;> cases hq : q a <;> cases hr : r a <;>
      simp [hp,hq,hr] at * <;> omega

theorem inclusion_three {n : Nat} (p q r : (Fin n → Bool) → Bool) :
    count (fun a => !p a && !q a && !r a) + count p + count q + count r +
      count (fun a => p a && q a && r a) =
    2^n + count (fun a => p a && q a) + count (fun a => p a && r a) + count (fun a => q a && r a) := by
  exact (inclusion_three_list (CanonicalColumns.columns n).values p q r).trans (by
    rw [CanonicalColumns.columns_length]; rfl)

end NPFormal.CountCubes
