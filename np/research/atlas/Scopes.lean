import Std

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasScopes

variable {α W : Type}

/-- Finite bases are sets. Competitors may keep repeated records. -/
theorem weighted_subset (w : α → Nat) (xs ys : List α)
    (distinct : xs.Nodup) (sub : xs ⊆ ys) :
    (xs.map w).sum ≤ (ys.map w).sum := by
  classical
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
    have mem : a ∈ ys := sub (by simp)
    have rest : xs ⊆ ys.erase a := by
      intro b hb
      have ne : b ≠ a := by intro h; exact absent (h ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
    have step := ih _ tail rest
    have perm := (List.perm_cons_erase mem).map w
    have sums : ∀ {l r : List Nat}, l.Perm r → l.sum = r.sum := by
      intro l r e
      induction e with
      | nil => rfl
      | cons _ _ h => simp [h]
      | swap => simp [Nat.add_left_comm]
      | trans _ _ h k => exact h.trans k
    rw [sums perm]
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add_left step _

def Covers (R : α → α → Prop) (original chosen : List α) : Prop :=
  chosen ⊆ original ∧ ∀ b ∈ original, ∃ a ∈ chosen, R a b

/-- Under one-record justification a minimal record must survive. This also
    bounds every nonnegative additive price and preserves complete assignments. -/
theorem basis_minimum (R : α → α → Prop) (holds : α → W → Prop)
    (sound : ∀ a b, R a b → ∀ x, holds a x → holds b x)
    (original basis : List α) (distinct : basis.Nodup)
    (covers : Covers R original basis)
    (minimal : ∀ b ∈ basis, ∀ a ∈ original, R a b → a = b) :
    (∀ x, (∀ a ∈ basis, holds a x) ↔ ∀ b ∈ original, holds b x) ∧
    ∀ other, Covers R original other → basis ⊆ other ∧
      ∀ w : α → Nat, (basis.map w).sum ≤ (other.map w).sum := by
  constructor
  · intro x
    constructor
    · intro h b hb
      obtain ⟨a, ha, rel⟩ := covers.2 b hb
      exact sound a b rel x (h a ha)
    · exact fun h a ha => h a (covers.1 ha)
  · intro other spec
    have sub : basis ⊆ other := by
      intro b hb
      obtain ⟨a, ha, rel⟩ := spec.2 b (covers.1 hb)
      exact minimal b hb a (spec.1 ha) rel ▸ ha
    exact ⟨sub, fun w => weighted_subset w _ _ distinct sub⟩

theorem clause_sound (a b : List α) (sub : a ⊆ b) (x : α → Prop) :
    (∃ i ∈ a, x i) → ∃ j ∈ b, x j := by
  rintro ⟨i, hi, h⟩
  exact ⟨i, sub hi, h⟩

/-- Every admissible probe (a pair or permutation cover) requests a set of
    physical edges. Keeping the union preserves all probes and is necessary. -/
theorem support_minimum (request : W → α → Prop) (valid : W → Prop)
    (kept : List α) (distinct : kept.Nodup)
    (exactSupport : ∀ a, a ∈ kept ↔ ∃ p, valid p ∧ request p a) :
    (∀ p, valid p → ∀ a, request p a → a ∈ kept) ∧
    ∀ other : List α, (∀ p, valid p → ∀ a, request p a → a ∈ other) →
      kept ⊆ other ∧ kept.length ≤ other.length := by
  refine ⟨fun p hp a ha => (exactSupport a).mpr ⟨p,hp,ha⟩, ?_⟩
  intro other ok
  have sub : kept ⊆ other := by
    intro a ha
    obtain ⟨p,hp,h⟩ := (exactSupport a).mp ha
    exact ok p hp a h
  exact ⟨sub, distinct.length_le_of_subset sub⟩

/-- Three distinct part positions are consumed by every selected triple. -/
theorem triple_capacity (k : Nat) (used ambient : List α)
    (h : used.length = 3*k) (disjoint : used.Nodup) (sub : used ⊆ ambient) :
    3*k ≤ ambient.length := h ▸ disjoint.length_le_of_subset sub

/-- A nonempty signed/unsigned field format sets a one-bit floor. On a
    primitive integer ray, multiplication cannot reduce any unsigned width. -/
theorem payload_minimum (value multiple width : Nat) (pos : 1 ≤ multiple)
    (widthPos : 1 ≤ width) (fits : value * multiple < 2^width) :
    1 ≤ width ∧ value < 2^width :=
  ⟨widthPos, Nat.lt_of_le_of_lt (by simpa using Nat.mul_le_mul_left value pos) fits⟩

def cut (a b : Bool) : Nat := if a = b then 0 else 1

def square (opposite b c u v : Bool) : Nat :=
  if opposite then cut b c + cut c u + cut u v + cut v b
  else cut b u + cut u c + cut c v + cut v b

/-- Each private square has exactly one maximizer even including the soft
    contact. Its maximum realizes the intended polarity plus four. -/
theorem square_fiber (a b neg c u v : Bool) :
    let score := square neg b c u v + cut a c
    let best := 4 + cut a (b != neg)
    score ≤ best ∧ (score = best ↔ c = (b != neg) ∧ u = (b == neg) ∧ v = !b) := by
  cases a <;> cases b <;> cases neg <;> cases c <;> cases u <;> cases v <;> decide

/-- With one soft contact, strict local dominance requires losing at least
    two hard edges. A wrong parity costs exactly one edge per private path.
    Equality needs even paths of length ≥2. Inversion needs odd paths and
    simplicity permits at most one path of length 1. -/
theorem private_square_minimum (paths hard : Nat) (neg : Bool)
    (dominance : 1 < paths)
    (lengths : if neg then 3 * paths ≤ hard + 2 else 2 * paths ≤ hard) :
    4 ≤ hard ∧ 2 ≤ hard - paths := by
  cases neg <;> simp at lengths <;> omega

theorem contact_bank_minimum (units distinctPositive direct clones vertices edges : Nat)
    (one : direct ≤ distinctPositive) (account : units = direct + clones)
    (wireNodes : 3 * clones ≤ vertices) (wireEdges : direct + 5 * clones ≤ edges) :
    3*(units-distinctPositive) ≤ vertices ∧
    units + 4*(units-distinctPositive) ≤ edges := by omega

/-- No contact can compensate for another contact's loss. The premise for
    each contact is square_fiber, with its own local maximizing condition. -/
theorem bank_fiber (score best : α → Nat) (tight : α → Prop)
    (bound : ∀ i, score i ≤ best i ∧ (score i = best i ↔ tight i)) (bank : List α) :
    (bank.map score).sum ≤ (bank.map best).sum ∧
    ((bank.map score).sum = (bank.map best).sum ↔ ∀ i ∈ bank, tight i) := by
  induction bank with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨le, eq⟩ := bound i
    obtain ⟨rest, iffTail⟩ := ih
    simp only [List.map_cons, List.sum_cons, List.forall_mem_cons, ← eq, ← iffTail]
    omega

/-- Left names are the two input ports. Right names are arbitrary helpers. -/
abbrev Atom (ι : Type) := (Bool ⊕ ι) × Bool

def readPort {ι : Type} (a b : Bool) (x : ι → Bool) : Bool ⊕ ι → Bool
  | .inl true => a
  | .inl false => b
  | .inr i => x i

def evalOR {ι : Type} (f : List (List (Atom ι))) (a b : Bool) (x : ι → Bool) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, readPort a b x l.1 = l.2

theorem asserted_or (a b : Bool) :
    evalOR (ι := Empty) [[(.inl true,true),(.inl false,true)]] a b Empty.elim ↔
      (a || b) = true := by
  constructor
  · intro h
    obtain ⟨l, hl, ok⟩ := h _ (List.mem_singleton_self _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · change a = true at ok
      simp [ok]
    · change b = true at ok
      simp [ok]
  · intro h c hc
    obtain rfl := List.mem_singleton.mp hc
    rcases Bool.or_eq_true_iff.mp h with ha | hb
    · exact ⟨(.inl true,true), by simp, ha⟩
    · exact ⟨(.inl false,true), by simp, hb⟩

theorem asserted_or_minimum {ι : Type} (f : List (List (Atom ι)))
    (correct : ∀ a b, (∃ x, evalOR f a b x) ↔ (a || b) = true) :
    1 ≤ f.length ∧ 2 ≤ (f.map List.length).sum := by
  have h : ¬∃ x, evalOR f false false x := by simp [correct]
  obtain ⟨x,yes⟩ := (correct true false).mpr rfl
  obtain ⟨y,yes'⟩ := (correct false true).mpr rfl
  cases f with
  | nil => exact False.elim (h ⟨x, by simp [evalOR]⟩)
  | cons c cs =>
    constructor
    · simp
    · apply Nat.le_of_not_gt
      intro low
      have nonempty : ∀ d ∈ c::cs, 1 ≤ d.length := by
        intro d hd
        obtain ⟨l,hl,_⟩ := yes d hd
        exact List.length_pos_of_mem hl
      have cpos := nonempty c (by simp)
      simp only [List.map_cons, List.sum_cons] at low
      cases cs with
      | cons e es =>
        have epos := nonempty e (by simp)
        simp only [List.map_cons, List.sum_cons] at low
        omega
      | nil =>
        cases c with
        | nil => simp at cpos
        | cons l ls =>
          simp at low
          have empty : ls = [] := by apply List.eq_nil_of_length_eq_zero; omega
          subst ls
          rcases l with ⟨i, v⟩
          exfalso
          apply h
          cases i with
          | inl port =>
            cases port
            · exact ⟨x, by simpa [evalOR,readPort] using yes⟩
            · exact ⟨y, by simpa [evalOR,readPort] using yes'⟩
          | inr j => exact ⟨x, by simpa [evalOR,readPort] using yes⟩

end NPFormal.AtlasScopes
