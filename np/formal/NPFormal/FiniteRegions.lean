import NPFormal.CountCubes
set_option linter.unusedSimpArgs false
namespace NPFormal.FiniteRegions

def card {A : Type} (xs : List A) (p : A → Bool) : Nat := (xs.filter p).length

def indicator (b : Bool) : Nat := if b then 1 else 0

def mass {A : Type} (xs : List A) (f : A → Nat) := (xs.map f).sum

/-- Counts list occurrences; no uniqueness hypothesis is needed. -/
theorem card_complement {A : Type} (xs : List A) (p : A → Bool) :
    card xs (fun i => !(p i))+card xs p=xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases value : p a <;> simp [card,value] at * <;> omega

theorem mass_add {A : Type} (xs : List A) (f g : A → Nat) :
    mass xs (fun x => f x+g x)=mass xs f+mass xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [mass] at *; omega

theorem mass_mul {A : Type} (xs : List A) (k : Nat) (f : A → Nat) :
    mass xs (fun x => k*f x)=k*mass xs f := by
  induction xs with
  | nil => simp [mass,List.map_const',List.sum_replicate_nat]
  | cons x xs ih => simp [mass,Nat.mul_add] at *; omega

theorem mass_congr {A : Type} (xs : List A) (f g : A → Nat) (h : ∀ x, f x=g x) :
    mass xs f=mass xs g := congrArg List.sum (List.map_congr_left (fun x _ => h x))

theorem card_mass {A : Type} (xs : List A) (p : A → Bool) :
    card xs p=mass xs (fun x => indicator (p x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [card,mass,indicator,h] at * <;> omega

/-- Exchange finite sums without a uniqueness or set-enumeration premise. -/
theorem mass_swap {A B : Type} (xs : List A) (ys : List B) (f : A → B → Nat) :
    mass xs (fun x => mass ys (f x))=mass ys (fun y => mass xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [mass,List.map_const',List.sum_replicate_nat]
  | cons x rest ih =>
    change mass ys (f x)+mass rest (fun a => mass ys (f a))=
      mass ys (fun y => f x y+mass rest (fun a => f a y))
    rw [mass_add,ih]

theorem mass_le {A : Type} (xs : List A) (f g : A → Nat) (bound : ∀ a∈xs,f a≤g a) :
    mass xs f≤mass xs g := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    exact Nat.add_le_add (bound a (by simp)) (ih (fun b member => bound b (by simp [member])))

theorem mass_const {A : Type} (xs : List A) (k : Nat) : mass xs (fun _ => k)=k*xs.length := by
  simp [mass,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

theorem mass_le_const {A : Type} (xs : List A) (f : A → Nat) (k : Nat) (bound : ∀ a∈xs,f a≤k) :
    mass xs f≤k*xs.length := by
  rw [← mass_const xs k]
  exact mass_le xs f (fun _ => k) bound

theorem mass_tight {A : Type} (xs : List A) (f : A → Nat) (k : Nat)
    (bound : ∀ a∈xs,f a≤k) (tight : mass xs f=k*xs.length) : ∀ a∈xs,f a=k := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have first := bound a (by simp)
    have later : ∀ b∈rest,f b≤k := fun b member => bound b (by simp [member])
    have restBound := mass_le_const rest f k later
    have combined : f a+mass rest f=k*(rest.length+1) := tight
    simp only [Nat.mul_add,Nat.mul_one] at combined
    have head : f a=k := by omega
    have tail : mass rest f=k*rest.length := by omega
    intro b member
    rcases List.mem_cons.mp member with same | inside
    · simpa [same] using head
    · exact ih later tail b inside

theorem card_product {A B : Type} (xs : List A) (ys : List B) (p : A × B → Bool) :
    card (xs.flatMap (fun a => ys.map (fun b => (a,b)))) p=
      mass xs (fun a => card ys (fun b => p (a,b))) := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simpa [card,mass,List.filter_map,Function.comp_def] using
      congrArg (fun n => (ys.filter (fun b => p (a,b))).length+n) ih

theorem mass_equal {A : Type} (xs : List A) (f g : A → Nat)
    (lower : ∀ a∈xs,f a≤g a) (same : mass xs f=mass xs g) : ∀ a∈xs,f a=g a := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
    have first := lower a (by simp)
    have later : ∀ b∈rest,f b≤g b := fun b member => lower b (by simp [member])
    have restBound := mass_le rest f g later
    change f a+mass rest f=g a+mass rest g at same
    have head : f a=g a := by omega
    have tail : mass rest f=mass rest g := by omega
    intro b member
    rcases List.mem_cons.mp member with equal | inside
    · simpa [equal] using head
    · exact ih later tail b inside

structure Signature where
  a : Nat
  b : Nat
  c : Nat
  ab : Nat
  ac : Nat
  bc : Nat
  t : Nat

def signature {A : Type} (xs : List A) (p q r : A → Bool) : Signature :=
  ⟨card xs p,card xs q,card xs r,card xs (fun i => p i && q i),
    card xs (fun i => p i && r i),card xs (fun i => q i && r i),
    card xs (fun i => p i && q i && r i)⟩

/-- Cardinalities may count list occurrences. No uniqueness or untrusted
    precomputed Venn decomposition is assumed. -/
theorem pair_union {A : Type} (xs : List A) (p q : A → Bool) :
    card xs (fun i => p i || q i) + card xs (fun i => p i && q i) = card xs p + card xs q := by
  induction xs with
  | nil => rfl
  | cons i xs ih => cases hp : p i <;> cases hq : q i <;> simp [card,hp,hq] at * <;> omega

theorem triple_union {A : Type} (xs : List A) (p q r : A → Bool) :
    card xs (fun i => p i || q i || r i) + card xs (fun i => p i && q i) +
      card xs (fun i => p i && r i) + card xs (fun i => q i && r i) =
      card xs p + card xs q + card xs r + card xs (fun i => p i && q i && r i) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    cases hp : p i <;> cases hq : q i <;> cases hr : r i <;> simp [card,hp,hq,hr] at * <;> omega

theorem venn_bounds {A : Type} (xs : List A) (p q r : A → Bool) :
    let s := signature xs p q r
    s.ab ≤ s.a ∧ s.ab ≤ s.b ∧ s.ac ≤ s.a ∧ s.ac ≤ s.c ∧ s.bc ≤ s.b ∧ s.bc ≤ s.c ∧
      s.t ≤ s.ab ∧ s.t ≤ s.ac ∧ s.t ≤ s.bc ∧
      s.ab+s.ac ≤ s.a+s.t ∧ s.ab+s.bc ≤ s.b+s.t ∧ s.ac+s.bc ≤ s.c+s.t := by
  induction xs with
  | nil => simp [signature,card]
  | cons i xs ih =>
    cases hp : p i <;> cases hq : q i <;> cases hr : r i <;>
      simp [signature,card,hp,hq,hr] at * <;> omega

theorem zero_at {A : Type} (xs : List A) (p : A → Bool) (zero : card xs p=0)
    (i : A) (member : i ∈ xs) : p i=false := by
  cases hp : p i with
  | false => rfl
  | true =>
    have h := List.length_pos_of_mem (List.mem_filter.mpr ⟨member,hp⟩)
    change 0 < card xs p at h
    omega

theorem full {A : Type} (xs : List A) (p : A → Bool) (h : ∀ i ∈ xs, p i=true) : card xs p=xs.length := by
  rw [card,List.filter_eq_self.mpr h]

end NPFormal.FiniteRegions
