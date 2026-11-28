import NPFormal.FiniteRegions
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.WeightedCosts
open FiniteRegions

theorem constant {A : Type} (xs : List A) (base : Nat) : mass xs (fun _ => base)=xs.length*base := by
  simp [mass,List.map_const',List.sum_replicate_nat]

theorem zero_iff {A : Type} (xs : List A) (f : A → Nat) :
    mass xs f=0 ↔ ∀ x ∈ xs, f x=0 := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    change f a+mass xs f=0 ↔ ∀ x ∈ a::xs, f x=0
    rw [Nat.add_eq_zero_iff,ih]
    constructor
    · rintro ⟨head,tail⟩ x member
      rcases List.mem_cons.mp member with same | later
      · simpa only [same] using head
      · exact tail x later
    · intro all
      exact ⟨all a (by simp),fun x member => all x (by simp [member])⟩

theorem shift {A : Type} (xs : List A) (f : A → Nat) (base : Nat)
    (minimum : ∀ x ∈ xs, base≤f x) :
    mass xs f=xs.length*base+mass xs (fun x => f x-base) := by
  induction xs with
  | nil => simp [mass]
  | cons a xs ih =>
    have head := minimum a (by simp)
    have tail := ih (fun x member => minimum x (by simp [member]))
    simp only [mass,List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul] at *
    omega

theorem lower_bound {A : Type} (xs : List A) (f : A → Nat) (base : Nat)
    (minimum : ∀ x ∈ xs, base≤f x) : xs.length*base≤mass xs f := by
  have formula := shift xs f base minimum
  omega

theorem tight {A : Type} (xs : List A) (f : A → Nat) (base : Nat)
    (minimum : ∀ x ∈ xs, base≤f x) :
    mass xs f≤xs.length*base ↔ ∀ x ∈ xs, f x=base := by
  have formula := shift xs f base minimum
  constructor
  · intro bound x member
    have zero : mass xs (fun x => f x-base)=0 := by omega
    have point := (zero_iff xs (fun x => f x-base)).mp zero x member
    have lower := minimum x member
    omega
  · intro all
    have zero : mass xs (fun x => f x-base)=0 := (zero_iff xs _).mpr (by
      intro x member
      rw [all x member,Nat.sub_self])
    omega

theorem normalize {A : Type} (xs : List A) (f : A → Nat) (base budget : Nat)
    (minimum : ∀ x ∈ xs, base≤f x) (room : xs.length*base≤budget) :
    mass xs f≤budget ↔ mass xs (fun x => f x-base)≤budget-xs.length*base := by
  have formula := shift xs f base minimum
  omega

theorem below_minimum {A : Type} (xs : List A) (f : A → Nat) (base budget : Nat)
    (minimum : ∀ x ∈ xs, base≤f x) (small : budget<xs.length*base) : ¬mass xs f≤budget := by
  have lower := lower_bound xs f base minimum
  omega

def affine (base gap : Nat) (good : Bool) : Nat := if good then base else base+gap

theorem affine_tight {A : Type} (xs : List A) (good : A → Bool) (base gap : Nat) (positive : 0<gap) :
    mass xs (fun x => affine base gap (good x))≤xs.length*base ↔ ∀ x ∈ xs, good x=true := by
  have minimum : ∀ x ∈ xs, base≤affine base gap (good x) := by
    intro x _
    cases good x <;> simp [affine]
  rw [tight xs _ base minimum]
  constructor
  · intro all x member
    have bound := all x member
    cases valid : good x with
    | true => rfl
    | false => simp [affine,valid] at bound; omega
  · intro all x member
    simp only [affine,all x member,ite_true]

end NPFormal.WeightedCosts
