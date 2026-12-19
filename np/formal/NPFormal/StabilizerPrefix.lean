import NPFormal.PartialSelection

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.StabilizerPrefix
open NPFormal.LexSelection

/-- A cell is the list of bits contributed by one earlier label.
For an undirected pair it has length one, for a directed pair two. -/
abbrev Matrix := Nat → Nat → Key
abbrev Keys := Nat → Nat → Key

def raw (m : Matrix) (j : Nat) : Nat → Key
  | 0 => []
  | i+1 => raw m j i ++ m i j

def view (m : Matrix) (w : Nat) : Keys := fun i j => (raw m j i).take w

def act (m : Matrix) (π : Nat → Nat) : Matrix := fun a b => m (π a) (π b)

/-- A transposition internal to the tail permutes the current keys.
This assertion is independent of its effects on pairs inside the tail. -/
theorem equivariant (m : Matrix) (π : Nat → Nat) (w r i j : Nat)
    (fixed : ∀ a, a < r → π a = a) (le : i ≤ r) :
    view (act m π) w i j = view m w i (π j) := by
  have rawEq : raw (act m π) j i = raw m (π j) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [raw, raw, ih (by omega)]
      simp only [act, fixed i (by omega)]
  simp only [view, rawEq]

/-- Every selected key through p bounds the whole remaining tail. -/
def stars (f : Keys) (p n : Nat) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ p → i < j → j < n → f i i ≤ f i j

/-- An exchange of later labels preserves all earlier star bounds.
In the comparison between p and p+1 this uses only the old key width. -/
theorem transport (m : Matrix) (π : Nat → Nat) (w p n : Nat)
    (fixed : ∀ a, a ≤ p → π a = a)
    (tail : ∀ a, p < a → a < n → p < π a ∧ π a < n)
    (prior : stars (view m w) p n) : stars (view (act m π) w) p n := by
  intro i j lo hi lt hn
  have eq := equivariant m π w (p+1) i (fixed := fun a h => fixed a (by omega))
  rw [eq i (by omega), eq j (by omega), fixed i hi]
  by_cases h : j ≤ p
  · rw [fixed j h]
    exact prior i j lo hi lt hn
  · obtain ⟨hl,hu⟩ := tail j (by omega) hn
    exact prior i (π j) lo hi (by omega) hu

theorem take_le (a b : Key) (w : Nat) (ab : a ≤ b) : a.take w ≤ b.take w := by
  induction w generalizing a b with
  | zero => simp
  | succ w ih =>
    cases a with
    | nil => simp
    | cons x xs =>
      cases b with
      | nil => simp at ab
      | cons y ys =>
        rw [List.cons_le_cons_iff] at ab
        simp only [List.take_succ_cons, List.cons_le_cons_iff]
        rcases ab with h | ⟨e,h⟩
        · exact Or.inl h
        · exact Or.inr ⟨e,ih xs ys h⟩

def nested (f : Keys) : Prop :=
  ∀ i j k, i < j → i < k → f (i+1) j ≤ f (i+1) k → f i j ≤ f i k

theorem grows (m : Matrix) (d w : Nat)
    (width : ∀ a j, a < j → (m a j).length = d) : nested (view m w) := by
  have size (i j : Nat) (h : i ≤ j) : (raw m j i).length = i*d := by
    induction i with
    | zero => simp [raw]
    | succ i ih =>
      rw [raw, List.length_append, ih (by omega), width i j (by omega), Nat.succ_mul]
  intro i j k hj hk h
  have proj (z : Nat) (hz : i < z) :
      (view m w (i+1) z).take (i*d) = view m w i z := by
    unfold view
    rw [List.take_take, Nat.min_comm, ← List.take_take, raw, ← size i z (by omega)]
    simp
  have bound := take_le _ _ (i*d) h
  rw [proj j hj, proj k hk] at bound
  exact bound

/-- The compiler keeps one adjacent comparison per finished pass and
the entire last star. Prefix projection recovers the omitted bounds. -/
def retained (f : Keys) (p n : Nat) : Prop :=
  ∀ i j, 1 ≤ i → i ≤ p → i < j → j < n → i = p ∨ j = i+1 → f i i ≤ f i j

theorem exact_retention (f : Keys) (p n : Nat) (pref : nested f) :
    retained f p n ↔ stars f p n := by
  constructor
  · intro short i j lo hi lt hn
    induction gap : p-i generalizing i with
    | zero => exact short i j lo hi lt hn (Or.inl (by omega))
    | succ k ih =>
      have a := short i (i+1) lo hi (by omega) (by omega) (Or.inr rfl)
      by_cases last : j = i+1
      · exact last.symm ▸ a
      have b := ih (i+1) (by omega) (by omega) (by omega) (by omega)
      exact List.le_trans a (pref i (i+1) j (by omega) lt b)
  · intro full i j lo hi lt hn _
    exact full i j lo hi lt hn

private theorem least (f : Nat → Key) (lo n : Nat) (ok : lo < n) :
    ∃ b, lo ≤ b ∧ b < n ∧ ∀ j, lo ≤ j → j < n → f b ≤ f j := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : lo = n
    · refine ⟨n, by omega, by omega, ?_⟩
      intro j a b
      rw [show j = n by omega]
      exact List.le_refl _
    obtain ⟨b,hb,hn,le⟩ := ih (by omega)
    rcases List.le_total (f b) (f n) with e | e
    · refine ⟨b,hb,by omega,?_⟩
      intro j a c
      by_cases last : j = n
      · exact last.symm ▸ e
      · exact le j a (by omega)
    · refine ⟨n,by omega,by omega,?_⟩
      intro j a c
      by_cases last : j = n
      · rw [last]
        exact List.le_refl _
      · exact List.le_trans e (le j a (by omega))

def exchange (i j x : Nat) := if x = i then j else if x = j then i else x

/-- Satisfiability under the checked transpositions. The minimum
argument chooses an entire matrix in the same orbit. It does not require
disjoint payload blocks, distinct keys or full canonicalization. -/
theorem selection (F : Matrix → Prop) (w p n : Nat) (h : p < n)
    (sym : ∀ m i j, F m → 1 ≤ i → i ≤ p → i < j → j < n → F (act m (exchange i j))) :
    (∃ m, F m) ↔ ∃ m, F m ∧ stars (view m w) p n := by
  constructor
  · intro initial
    induction p with
    | zero =>
      obtain ⟨m,hm⟩ := initial
      exact ⟨m,hm,fun _ _ _ _ _ _ => by omega⟩
    | succ p ih =>
      obtain ⟨m,f,old⟩ := ih (by omega) (fun u i j a b c => sym u i j a b (by omega))
      obtain ⟨b,hb,bn,minimal⟩ := least (view m w (p+1)) (p+1) n h
      let π := exchange (p+1) b
      have fix : ∀ a, a ≤ p → π a = a := by
        intro a ha
        unfold π exchange
        split <;> first | omega | split <;> omega
      have tail : ∀ a, p < a → a < n → p < π a ∧ π a < n := by
        intro a ha hn
        unfold π exchange
        split <;> first | omega | split <;> omega
      have image : F (act m π) := by
        by_cases same : p+1 = b
        · have e : π = id := by
            funext x
            change exchange (p+1) b x = x
            unfold exchange
            split <;> first | omega | split <;> omega
          rw [e]
          exact f
        exact sym m _ _ f (by omega) (by omega) (by omega) bn
      refine ⟨act m π, image, ?_⟩
      intro i j lo hi lt hn
      by_cases early : i ≤ p
      · exact transport m π w p n fix tail old i j lo early lt hn
      have eq := equivariant m π w (p+1) i (fixed := fun a ha => fix a (by omega))
      rw [eq i hi, eq j hi, show i = p+1 by omega, show π (p+1) = b by simp [π,exchange]]
      exact minimal _ (tail j (by omega) hn).1 (tail j (by omega) hn).2
  · rintro ⟨m,hf,_⟩
    exact ⟨m,hf⟩

/-- Each distinguished variable is the OR of a collection of fixed
positive literals. The two directions correspond to the long clause
and the family of binary clauses in the residual diagnostic. -/
def orRows (active : Nat → Prop) (inputs : Nat → Nat → Prop)
    (f : Nat → Bool) : Prop :=
  ∀ v, active v →
    (f v = true → ∃ k, inputs v k ∧ f k = true) ∧
    (∀ k, inputs v k → f k = true → f v = true)

/-- A symmetry supported on this set cannot change a model, even
if the clause set admits nonidentity permutations there. -/
theorem determined (active : Nat → Prop) (inputs : Nat → Nat → Prop)
    (outside : ∀ v k, active v → inputs v k → ¬active k)
    (f g : Nat → Bool) (hf : orRows active inputs f) (hg : orRows active inputs g)
    (fixed : ∀ k, ¬active k → f k = g k) : f = g := by
  funext v
  by_cases hv : active v
  · have eq : f v = true ↔ g v = true := by
      constructor
      · intro one
        obtain ⟨k,hk,h⟩ := (hf v hv).1 one
        exact (hg v hv).2 k hk ((fixed k (outside v k hv hk)).symm.trans h)
      · intro one
        obtain ⟨k,hk,h⟩ := (hg v hv).1 one
        exact (hf v hv).2 k hk ((fixed k (outside v k hv hk)).trans h)
    cases e : f v <;> cases b : g v <;> simp_all
  · exact fixed v hv

/-- If the model after an exchange agrees on fixed inputs and satisfies
the same defining rows, the two entire comparison keys must tie. -/
theorem tied (active : Nat → Prop) (inputs : Nat → Nat → Prop)
    (outside : ∀ v k, active v → inputs v k → ¬active k)
    (f g : Nat → Bool) (hf : orRows active inputs f) (hg : orRows active inputs g)
    (fixed : ∀ k, ¬active k → f k = g k) (encode : (Nat → Bool) → Matrix)
    (w i j : Nat) (lt : i < j)
    (move : encode g = act (encode f) (exchange i j)) :
    view (encode f) w i i = view (encode f) w i j := by
  have fix : ∀ a, a < i → exchange i j a = a := by
    intro a ha
    unfold exchange
    split <;> first | omega | split <;> omega
  have h := equivariant (encode f) (exchange i j) w i i i fix (by omega)
  rw [← move, ← determined active inputs outside f g hf hg fixed,
      show exchange i j i = j by simp [exchange]] at h
  exact h

end NPFormal.StabilizerPrefix
