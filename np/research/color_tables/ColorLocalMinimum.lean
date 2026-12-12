import ColorTableBounds

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ColorLocalMinimum
open ColorTableBridge (active active_iff rows rows_iff rows_nodup)

inductive Scope | constant | left | right | pair
  deriving DecidableEq

def Scope.key : Scope → Nat → Nat → List Nat
  | .constant, _, _ => []
  | .left, x, _ => [x]
  | .right, _, y => [y]
  | .pair, x, y => [x,y]

/-- Inclusion compares which of the two original columns are stored. -/
def Scope.included (a b : Scope) : Prop := a = .constant ∨ a = b ∨ b = .pair

structure Test where
  scope : Scope
  tape : List (List Nat)

def Test.admits (t : Test) (x y : Nat) : Prop := t.scope.key x y ∈ t.tape

def exactOn (left right : List Nat) (tests : List Test) : Prop :=
  ∀ x ∈ left, ∀ y ∈ right, (∀ t ∈ tests, t.admits x y) ↔ x ≠ y

def cheaper (a b : Test) : Prop :=
  a.scope.included b.scope ∧ a.tape.length ≤ b.tape.length

def unary (xs : List Nat) (forbidden : Nat) : List (List Nat) :=
  (xs.filter (· != forbidden)).map (fun x => [x])

def optimal (left right : List Nat) : List Test :=
  if active left right then
    match left, right with
    | [_], [_] => [⟨.constant, []⟩]
    | [a], _ => [⟨.right, unary right a⟩]
    | _, [b] => [⟨.left, unary left b⟩]
    | _, _ => [⟨.pair, rows left right⟩]
  else []

private theorem pair_truth {left right : List Nat} {x y : Nat}
    (hx : x ∈ left) (hy : y ∈ right) :
    (Test.mk .pair (rows left right)).admits x y ↔ x ≠ y :=
  ColorTableBridge.pair_iff.trans (by simp [hx,hy])

theorem optimal_exact (left right : List Nat) : exactOn left right (optimal left right) := by
  intro x hx y hy
  cases on : active left right
  · have ne : x ≠ y := by
      intro same
      have h := (active_iff _ _).mpr ⟨x, hx, same.symm ▸ hy⟩
      simp [on] at h
    simp [optimal, on, ne]
  · cases left with
    | nil => simp at hx
    | cons a as =>
      cases right with
      | nil => simp at hy
      | cons b bs =>
        cases as with
        | nil =>
          have eq := List.mem_singleton.mp hx
          subst x
          cases bs with
          | nil =>
            have eq := List.mem_singleton.mp hy
            subst y
            have eq : a = b := by simpa [active] using on
            simp [optimal, on, Test.admits, Scope.key, eq, active]
          | cons c cs =>
            simp only [optimal, on, ite_true, List.mem_singleton, forall_eq,
              Test.admits, Scope.key, unary, List.mem_map, List.mem_filter]
            constructor
            · rintro ⟨v, ⟨_, ne⟩, same⟩
              have eq := List.mem_singleton.mp (show v ∈ [y] by simp [← same])
              exact Ne.symm (eq ▸ (bne_iff_ne.mp ne))
            · intro ne
              exact ⟨y, ⟨hy, bne_iff_ne.mpr ne.symm⟩, rfl⟩
        | cons d ds =>
          cases bs with
          | nil =>
            have eq := List.mem_singleton.mp hy
            subst y
            simp only [optimal, on, ite_true, List.mem_singleton, forall_eq,
              Test.admits, Scope.key, unary, List.mem_map, List.mem_filter]
            constructor
            · rintro ⟨v, ⟨_, ne⟩, same⟩
              have eq := List.mem_singleton.mp (show v ∈ [x] by simp [← same])
              exact eq ▸ (bne_iff_ne.mp ne)
            · intro ne
              exact ⟨x, ⟨hx, bne_iff_ne.mpr ne⟩, rfl⟩
          | cons c cs =>
            simpa [optimal, on] using pair_truth hx hy

private theorem rejecting {left right : List Nat} {tests : List Test}
    (faithful : exactOn left right tests) {x : Nat} (hx : x ∈ left) (hy : x ∈ right) :
    ∃ t ∈ tests, ¬t.admits x x := by
  by_cases found : ∃ t ∈ tests, ¬t.admits x x
  · exact found
  · exfalso
    apply (faithful x hx x hy).mp _ rfl
    intro t ht
    by_cases h : t.admits x x
    · exact h
    · exact (found ⟨t, ht, h⟩).elim

private theorem alternative (xs : List Nat) (unique : xs.Nodup) (size : 2 ≤ xs.length)
    (avoid : Nat) : ∃ x ∈ xs, x ≠ avoid := by
  by_cases found : ∃ x ∈ xs, x ≠ avoid
  · exact found
  · have bound := unique.length_le_of_subset (l₂ := [avoid]) (by
      intro x hx
      apply List.mem_singleton.mpr
      by_cases eq : x = avoid
      · exact eq
      · exact False.elim (found ⟨x, hx, eq⟩))
    simp only [List.length_cons, List.length_nil] at bound
    omega

private theorem unary_right_bound {left right : List Nat} {tests : List Test} {t : Test} {x : Nat}
    (faithful : exactOn left right tests) (hr : right.Nodup) (ht : t ∈ tests)
    (hx : x ∈ left) (size : 2 ≤ right.length)
    (bad : ¬t.admits x x) : cheaper ⟨.right, unary right x⟩ t := by
  obtain ⟨y, hy, diff⟩ := alternative right hr size x
  have hit := (faithful x hx y hy).mpr diff.symm t ht
  have scope : t.scope = .right ∨ t.scope = .pair := by
    cases h : t.scope <;> simp [h]
    · exact (bad (by simpa [Test.admits, h, Scope.key] using hit)).elim
    · exact (bad (by simpa [Test.admits, h, Scope.key] using hit)).elim
  let candidates := (right.filter (· != x)).map (fun y => t.scope.key x y)
  have valid : ∀ row ∈ candidates, row ∈ t.tape := by
    intro row present
    obtain ⟨v, h, rfl⟩ := List.mem_map.mp present
    obtain ⟨hv, ne⟩ := List.mem_filter.mp h
    exact (faithful x hx v hv).mpr (Ne.symm (by simpa using ne)) t ht
  have unique : candidates.Nodup := by
    have filtered : (right.filter (· != x)).Nodup := hr.filter _
    apply filtered.map
    intro u v different eq
    apply different
    rcases scope with h | h <;> simpa [h, Scope.key] using eq
  exact ⟨by rcases scope with h | h <;> simp [Scope.included, h],
    by simpa [unary, candidates] using unique.length_le_of_subset valid⟩

private theorem unary_left_bound {left right : List Nat} {tests : List Test} {t : Test} {x : Nat}
    (faithful : exactOn left right tests) (hl : left.Nodup) (ht : t ∈ tests)
    (hx : x ∈ right) (size : 2 ≤ left.length)
    (bad : ¬t.admits x x) : cheaper ⟨.left, unary left x⟩ t := by
  obtain ⟨y, hy, diff⟩ := alternative left hl size x
  have hit := (faithful y hy x hx).mpr diff t ht
  have scope : t.scope = .left ∨ t.scope = .pair := by
    cases h : t.scope <;> simp [h]
    · exact (bad (by simpa [Test.admits, h, Scope.key] using hit)).elim
    · exact (bad (by simpa [Test.admits, h, Scope.key] using hit)).elim
  let candidates := (left.filter (· != x)).map (fun y => t.scope.key y x)
  have valid : ∀ row ∈ candidates, row ∈ t.tape := by
    intro row present
    obtain ⟨v, h, rfl⟩ := List.mem_map.mp present
    obtain ⟨hv, ne⟩ := List.mem_filter.mp h
    exact (faithful v hv x hx).mpr (by simpa using ne) t ht
  have unique : candidates.Nodup := by
    have filtered : (left.filter (· != x)).Nodup := hl.filter _
    apply filtered.map
    intro u v different eq
    apply different
    rcases scope with h | h <;> simpa [h, Scope.key] using eq
  exact ⟨by rcases scope with h | h <;> simp [Scope.included, h],
    by simpa [unary, candidates] using unique.length_le_of_subset valid⟩

private theorem pair_bound {left right : List Nat} {tests : List Test} {t : Test} {x : Nat}
    (faithful : exactOn left right tests) (hl : left.Nodup) (hr : right.Nodup)
    (ht : t ∈ tests) (hx : x ∈ left) (hy : x ∈ right)
    (leftSize : 2 ≤ left.length) (rightSize : 2 ≤ right.length)
    (bad : ¬t.admits x x) : cheaper ⟨.pair, rows left right⟩ t := by
  obtain ⟨a, ha, neA⟩ := alternative left hl leftSize x
  obtain ⟨b, hb, neB⟩ := alternative right hr rightSize x
  have otherLeft := (faithful a ha x hy).mpr neA t ht
  have otherRight := (faithful x hx b hb).mpr neB.symm t ht
  have scope : t.scope = .pair := by
    cases h : t.scope <;> simp [h]
    · exact (bad (by simpa [Test.admits, h, Scope.key] using otherLeft)).elim
    · exact (bad (by simpa [Test.admits, h, Scope.key] using otherRight)).elim
    · exact (bad (by simpa [Test.admits, h, Scope.key] using otherLeft)).elim
  refine ⟨Or.inr (Or.inr scope), ?_⟩
  apply (rows_nodup hl hr).length_le_of_subset
  intro row present
  obtain ⟨u, hu, v, hv, ne, rfl⟩ := rows_iff.mp present
  simpa [Test.admits, scope, Scope.key] using (faithful u hu v hv).mpr ne t ht

/-- Every nonvacuous edge emits one optimal table. In every equivalent tape
    at least one table contains its columns and at least as many rows. -/
theorem minimal_table (left right : List Nat) (hl : left.Nodup) (hr : right.Nodup)
    (tests : List Test) (faithful : exactOn left right tests) :
    ∀ a ∈ optimal left right, ∃ t ∈ tests, cheaper a t := by
  intro a ha
  cases on : active left right
  · simp [optimal, on] at ha
  · obtain ⟨x, hx, hy⟩ := (active_iff _ _).mp on
    obtain ⟨t, ht, bad⟩ := rejecting faithful hx hy
    refine ⟨t, ht, ?_⟩
    cases left with
    | nil => simp at hx
    | cons l ls =>
      cases right with
      | nil => simp at hy
      | cons r rs =>
        cases ls with
        | nil =>
          have eq := List.mem_singleton.mp hx
          subst x
          cases rs with
          | nil =>
            simp [optimal, on] at ha
            subst a
            exact ⟨Or.inl rfl, Nat.zero_le _⟩
          | cons b bs =>
            simp [optimal, on] at ha
            subst a
            exact unary_right_bound faithful hr ht hx (by simp) bad
        | cons b bs =>
          cases rs with
          | nil =>
            have eq := List.mem_singleton.mp hy
            subst x
            simp [optimal, on] at ha
            subst a
            exact unary_left_bound faithful hl ht hy (by simp) bad
          | cons c cs =>
            simp [optimal, on] at ha
            subst a
            exact pair_bound faithful hl hr ht hx hy (by simp) (by simp) bad

def Scope.columns {α : Type} (s : Scope) (x y : α) : List α :=
  match s with
  | .constant => []
  | .left => [x]
  | .right => [y]
  | .pair => [x, y]

def scopeSlots (t : Test) : Nat := (t.scope.columns () ()).length
def rowSlots (t : Test) : Nat := scopeSlots t * t.tape.length

def payload (indexBits leftBits rightBits : Nat) (t : Test) : Nat :=
  scopeSlots t * indexBits + t.tape.length * (t.scope.columns leftBits rightBits).sum

theorem measure_monotone {a b : Test} (lower : cheaper a b) (indexBits leftBits rightBits : Nat) :
    scopeSlots a ≤ scopeSlots b ∧ rowSlots a ≤ rowSlots b ∧
      payload indexBits leftBits rightBits a ≤ payload indexBits leftBits rightBits b := by
  have dims : scopeSlots a ≤ scopeSlots b ∧
      (a.scope.columns leftBits rightBits).sum ≤ (b.scope.columns leftBits rightBits).sum := by
    rcases a with ⟨a, ta⟩
    rcases b with ⟨b, tb⟩
    cases a <;> cases b <;> simp [cheaper, Scope.included] at lower <;>
      simp [scopeSlots, Scope.columns, Nat.le_add_left, Nat.le_add_right]
  exact ⟨dims.1, Nat.mul_le_mul dims.1 lower.2,
    Nat.add_le_add (Nat.mul_le_mul_right _ dims.1) (Nat.mul_le_mul lower.2 dims.2)⟩

private theorem at_most_one (left right : List Nat) : (optimal left right).length ≤ 1 := by
  unfold optimal
  split
  · split <;> exact Nat.le_refl 1
  · exact Nat.zero_le 1

private theorem term_le_sum {t : Test} {ts : List Test} (h : t ∈ ts) (m : Test → Nat) :
    m t ≤ (ts.map m).sum := by
  induction ts with
  | nil => simp at h
  | cons a rest ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp h with rfl | inRest
      · omega
      · have := ih inRest
        omega

theorem minimum_sum (left right : List Nat) (hl : left.Nodup) (hr : right.Nodup)
    (tests : List Test) (faithful : exactOn left right tests)
    (m : Test → Nat) (mono : ∀ a b, cheaper a b → m a ≤ m b) :
    ((optimal left right).map m).sum ≤ (tests.map m).sum := by
  cases h : optimal left right with
  | nil => simp
  | cons a rest =>
      have size := at_most_one left right
      rw [h, List.length_cons] at size
      have empty : rest = [] := List.length_eq_zero_iff.mp (by omega)
      subst rest
      obtain ⟨t, ht, cheap⟩ := minimal_table left right hl hr tests faithful a (by simp [h])
      simpa using Nat.le_trans (mono a t cheap) (term_le_sum ht m)

end NPFormal.ColorLocalMinimum
