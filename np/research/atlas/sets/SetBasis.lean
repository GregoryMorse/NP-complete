import AtlasBasis

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SetBasis
open AtlasBasis

variable {n : Nat}
abbrev Group (n : Nat) := Fin n → Bool

inductive Rule where
  | some | one | disjoint

def sub (a b : Group n) : Bool :=
  (List.finRange n).all fun i => !a i || b i

theorem sub_iff {a b : Group n} : sub a b = true ↔ ∀ i, a i = true → b i = true := by
  simp only [sub, List.all_eq_true, List.mem_finRange, true_implies]
  apply forall_congr'
  intro i
  cases a i <;> simp

def impliesRow (rule : Rule) (a b : Group n) : Bool :=
  match rule with
  | .some => sub a b
  | .one => sub a b && sub b a
  | .disjoint => sub b a

theorem equal_support {a b : Group n} (ab : sub a b = true) (ba : sub b a = true) : a = b := by
  funext i
  have h := sub_iff.mp ab i
  have k := sub_iff.mp ba i
  cases va : a i <;> cases vb : b i <;> simp_all

theorem one_iff (a b : Group n) : impliesRow .one a b = true ↔ a = b := by
  rw [impliesRow, Bool.and_eq_true]
  exact ⟨fun h => equal_support h.1 h.2, by rintro rfl; simp [sub_iff]⟩

theorem laws (r : Rule) : OrderLaws (@impliesRow n r) where
  refl a := by cases r <;> simp [impliesRow, sub_iff]
  trans {a b c} ab bc := by
    cases r with
    | some => exact sub_iff.mpr fun i h => sub_iff.mp bc i (sub_iff.mp ab i h)
    | one => exact (one_iff _ _).mpr (((one_iff _ _).mp ab).trans ((one_iff _ _).mp bc))
    | disjoint => exact sub_iff.mpr fun i h => sub_iff.mp ab i (sub_iff.mp bc i h)

theorem antisymm {r : Rule} {a b : Group n} (ab : impliesRow r a b = true)
    (ba : impliesRow r b a = true) : a = b := by
  cases r with
  | some => exact equal_support ab ba
  | one => exact (one_iff _ _).mp ab
  | disjoint => exact equal_support ba ab

def width (a : Group n) : Nat := ((List.finRange n).filter a).length

def useful (r : Rule) (a : Group n) : Bool :=
  match r with
  | .disjoint => decide (1 < width a)
  | _ => true

def core (r : Rule) (xs : List (Group n)) := basis (impliesRow r) (xs.filter (useful r))

/-- Each nontrivial old obligation must have a single supporting new one
    and conversely. Extra vacuous packing rows are allowed at full cost. -/
structure Competes (r : Rule) (xs other : List (Group n)) : Prop where
  sound : Justifies (impliesRow r) (xs.filter (useful r)) (other.filter (useful r))
  complete : Justifies (impliesRow r) (other.filter (useful r)) (xs.filter (useful r))

theorem active (r : Rule) (xs : List (Group n)) :
    (core r xs).filter (useful r) = core r xs := by
  apply List.filter_eq_self.mpr
  intro a ha
  exact (List.mem_filter.mp ((computed (laws r) (xs.filter (useful r))).1 ha)).2

theorem attains (r : Rule) (xs : List (Group n)) : Competes r xs (core r xs) := by
  obtain ⟨sublist, covers, _⟩ := computed (laws r) (xs.filter (useful r))
  constructor <;> rw [active]
  · exact fun a h => ⟨a, sublist h, (laws r).refl a⟩
  · exact covers

/-- All surviving groups are mandatory, even if a competitor introduces
    new groups or repeats some groups. The argument works in both orders. -/
theorem mandatory {r : Rule} {xs other : List (Group n)} (ok : Competes r xs other) :
    core r xs ⊆ other := by
  obtain ⟨keep, covers, sep⟩ := computed (laws r) (xs.filter (useful r))
  intro a ha
  obtain ⟨b, hb, ba⟩ := ok.complete a (keep ha)
  obtain ⟨c, hc, cb⟩ := ok.sound b hb
  obtain ⟨d, hd, dc⟩ := covers c hc
  have db := (laws r).trans dc cb
  have da := distinct sep hd ha ((laws r).trans db ba)
  subst d
  rw [antisymm db ba]
  exact (List.mem_filter.mp hb).1

theorem minimum {r : Rule} {xs other : List (Group n)} (ok : Competes r xs other)
    (price : Group n → Nat) :
    ((core r xs).map price).sum ≤ (other.map price).sum := by
  apply match_cost (laws r) price _ _ (computed (laws r) _).2.2
  exact fun a ha => ⟨a, mandatory ok ha, (laws r).refl a, (laws r).refl a, Nat.le_refl _⟩

theorem size {r : Rule} {xs other : List (Group n)} (ok : Competes r xs other) :
    (core r xs).length ≤ other.length ∧
    ((core r xs).map width).sum ≤ (other.map width).sum := by
  have ones (l : List (Group n)) : (l.map (fun _ => 1 : Group n → Nat)).sum = l.length := by
    induction l with
    | nil => rfl
    | cons a t ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_comm]
  exact ⟨by simpa only [ones] using minimum ok (fun _ => 1), minimum ok width⟩

end NPFormal.SetBasis
