import PositiveNaeAnchor

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PositiveNaeRows
open TripleBridge PositiveNaeAnchor

def clash {n : Nat} (a b : Literal n) : Bool := decide (a.index = b.index ∧ a.positive ≠ b.positive)

def taut {n : Nat} (c : Triple n) : Bool :=
  clash c.first c.second || clash c.first c.third || clash c.second c.third

abbrev clean (p : Input) : Input := ⟨p.n,p.tape.filter (fun t => !taut t)⟩

theorem clean_nontaut (p : Input) (t : Triple p.n) (mem : t ∈ (clean p).tape) :
    taut t = false := by
  have hit := (List.mem_filter.mp mem).2
  simpa using hit

private theorem clash_literal {n : Nat} (a b : Literal n) (h : clash a b = true) : b = negate a := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  obtain ⟨rel,different⟩ : i = j ∧ p ≠ q := of_decide_eq_true h
  subst j
  cases p <;> cases q <;> simp_all [negate]

private theorem same_sign {n : Nat} (a b : Literal n) (index : a.index = b.index)
    (good : clash a b = false) : a = b := by
  obtain ⟨i,p⟩ := a
  obtain ⟨j,q⟩ := b
  change i = j at index
  subst j
  cases p <;> cases q <;> simp_all [clash]

private theorem noClash {n : Nat} (t : Triple n) (h : taut t = false) :
    clash t.first t.second = false ∧ clash t.first t.third = false ∧ clash t.second t.third = false := by
  simpa [taut,Bool.or_eq_false_iff,and_assoc] using h

theorem taut_accepts {n : Nat} (t : Triple n) (w : Fin n → Bool) (h : taut t = true) :
    TripleBridge.holds false w t = true := by
  simp only [taut,Bool.or_eq_true] at h
  unfold TripleBridge.holds
  rcases h with (ab | ac) | bc
  · rw [clash_literal _ _ ab,eval_negate]
    exact opposite_left _ _
  · rw [clash_literal _ _ ac,eval_negate,tail_swap]
    exact opposite_left _ _
  · rw [clash_literal _ _ bc,eval_negate,swap,tail_swap]
    exact opposite_left _ _

theorem clean_accepts (kind : Kind) (h : kind.exact = false) (p : Input) (w : Fin p.n → Bool) :
    accepts kind (clean p) w = accepts kind p w := by
  have lists : (clean p).tape.all (TripleBridge.holds false w) = p.tape.all (TripleBridge.holds false w) := by
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro sat
      apply List.all_eq_true.mpr
      intro t mem
      cases status : taut t
      · exact List.all_eq_true.mp sat t (List.mem_filter.mpr ⟨mem,by simp [status]⟩)
      · exact taut_accepts t w status
    · intro sat
      exact List.all_eq_true.mpr (fun t mem => List.all_eq_true.mp sat t (List.mem_filter.mp mem).1)
  unfold accepts
  simp only [h,lists]

inductive Shape (n : Nat) where
  | unit
  | binary (a b : Literal n)
  | wide (row : Triple n)

def shape {n : Nat} (t : Triple n) : Shape n :=
  if t.first.index = t.second.index then
    if t.first.index = t.third.index then .unit else .binary t.first t.third
  else if t.first.index = t.third.index ∨ t.second.index = t.third.index then .binary t.first t.second
  else .wide t

def Shape.meaning {n : Nat} (s : Shape n) (w : Fin n → Bool) : Bool :=
  match s with
  | .unit => false
  | .binary a b => a.eval w != b.eval w
  | .wide row => TripleBridge.holds false w row

def Shape.check {n : Nat} : Shape n → Prop
  | .unit => True
  | .binary a b => a.index ≠ b.index
  | .wide row => Simple (row.first.index,row.second.index,row.third.index)

def Shape.isUnit {n : Nat} : Shape n → Bool
  | .unit => true
  | _ => false

def Shape.isBinary {n : Nat} : Shape n → Bool
  | .binary .. => true
  | _ => false

def Shape.literals {n : Nat} : Shape n → List (Literal n)
  | .unit => []
  | .binary a b => [a,b]
  | .wide row => row.literals

theorem shape_check {n : Nat} (t : Triple n) : (shape t).check := by
  unfold shape
  split
  · split
    · trivial
    · assumption
  · split
    · assumption
    · simp_all [Shape.check,Simple]

theorem shape_mem {n : Nat} (t : Triple n) (l : Literal n) (h : l ∈ (shape t).literals) :
    l ∈ t.literals := by
  unfold shape at h
  split at h
  · split at h
    · simp [Shape.literals] at h
    · simp [Shape.literals,Triple.literals] at h ⊢
      exact h.elim Or.inl (fun eq => Or.inr (Or.inr eq))
  · split at h
    · simp [Shape.literals,Triple.literals] at h ⊢
      exact h.elim Or.inl (fun eq => Or.inr (Or.inl eq))
    · exact h

theorem shape_semantics {n : Nat} (t : Triple n) (w : Fin n → Bool) (good : taut t = false) :
    (shape t).meaning w = TripleBridge.holds false w t := by
  obtain ⟨ab,ac,bc⟩ := noClash t good
  unfold shape
  split
  · rename_i h
    have eq := same_sign _ _ h ab
    split
    · rename_i k
      have eq' := same_sign _ _ k ac
      rw [TripleBridge.holds,← eq,← eq']
      cases t.first.eval w <;> rfl
    · rw [TripleBridge.holds,← eq]
      exact (repeat_left _ _).symm
  · split
    · rename_i pair
      rcases pair with h | h
      · have eq := same_sign _ _ h ac
        rw [TripleBridge.holds,← eq,tail_swap]
        exact (repeat_left _ _).symm
      · have eq := same_sign _ _ h bc
        rw [TripleBridge.holds,← eq,swap,tail_swap,repeat_left]
        cases ha : t.first.eval w <;> cases hb : t.second.eval w <;> simp [Shape.meaning,ha,hb]
    · rfl

def bad (p : Input) : Bool := (clean p).tape.any (fun t => (shape t).isUnit)

def binaries (p : Input) : Nat := ((clean p).tape.filter (fun t => (shape t).isBinary)).length

theorem bad_accepts (kind : Kind) (h : kind.exact = false) (p : Input) (badRow : bad p = true)
    (w : Fin p.n → Bool) : accepts kind p w = false := by
  obtain ⟨t,mem,unit⟩ := List.any_eq_true.mp badRow
  have wrong : TripleBridge.holds false w t = false := by
    rw [← shape_semantics t w (clean_nontaut p t mem)]
    cases sh : shape t <;> simp_all [Shape.meaning,Shape.isUnit]
  rw [← clean_accepts kind h p w]
  have allFalse : (clean p).tape.all (TripleBridge.holds false w) = false := by
    cases found : (clean p).tape.all (TripleBridge.holds false w)
    · rfl
    · have eq := List.all_eq_true.mp found t mem
      rw [wrong] at eq
      contradiction
  unfold accepts
  rw [h,allFalse]
  rfl

theorem no_unit (p : Input) (t : Triple p.n) (mem : t ∈ (clean p).tape) (valid : bad p = false) :
    (shape t).isUnit = false := by
  cases h : (shape t).isUnit
  · rfl
  · have forced : bad p = true := List.any_eq_true.mpr ⟨t,mem,h⟩
    rw [valid] at forced
    contradiction

theorem no_binary (p : Input) (t : Triple p.n) (mem : t ∈ (clean p).tape) (valid : binaries p = 0) :
    (shape t).isBinary = false := by
  cases h : (shape t).isBinary
  · rfl
  · have seen : t ∈ (clean p).tape.filter (fun t => (shape t).isBinary) := List.mem_filter.mpr ⟨mem,h⟩
    have empty := List.length_eq_zero_iff.mp valid
    rw [empty] at seen
    exact False.elim (List.not_mem_nil seen)

end NPFormal.PositiveNaeRows
