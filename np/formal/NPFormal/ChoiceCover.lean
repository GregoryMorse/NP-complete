import Std

set_option autoImplicit false
set_option warningAsError true

/-! Semantics of the finite-domain cover and forbidden-tuple passes.
These results are independent of the recognizer. Replay checks clause IDs. -/
namespace NPFormal.ChoiceCover

variable {A B C : Type} {k d : Nat}

/-- Some block has a witness in every bin. The local witness can depend
on the bin. It is the block that must be common to the entire cover. -/
def Cover (state : A → B → C → Prop) : Prop :=
  ∃ a, ∀ b, ∃ c, state a b c

/-- Sufficient conditions for the three coordinate moves. A local switch
can depend on the source. The middle move must cover each destination
uniformly over the local witnesses. The outer move must act on the
entire block. Neither uniqueness nor involutivity is needed. -/
structure Round (s t : A → B → C → Prop) where
  mid₁ : A → B → C → Prop
  mid₂ : A → B → C → Prop
  localStep : ∀ a b c, s a b c → ∃ z, mid₁ a b z
  incoming : ∀ a y, ∃ b, ∀ c, mid₁ a b c → mid₂ a y c
  shared : ∀ a, ∃ x, ∀ b c, mid₂ a b c → t x b c

theorem advance {s t : A → B → C → Prop} (r : Round s t) (h : Cover s) :
    Cover t := by
  obtain ⟨a,hs⟩ := h
  obtain ⟨x,hx⟩ := r.shared a
  refine ⟨x, fun y => ?_⟩
  obtain ⟨b,hb⟩ := r.incoming a y
  obtain ⟨c,hc⟩ := hs b
  obtain ⟨z,hz⟩ := r.localStep a b c hc
  exact ⟨z,hx y z (hb z hz)⟩

/-- For every positive or zero length chain, blocking one entire final
bin in each alternative contradicts the initial cover. -/
theorem refute (states : Nat → A → B → C → Prop)
    (start : Cover (states 0))
    (moves : ∀ i, i < d → Round (states i) (states (i+1)))
    (blocked : ∀ a, ∃ b, ∀ c, ¬states d a b c) : False := by
  have invariant : ∀ j, j ≤ d → Cover (states j) := by
    intro j
    induction j with
    | zero => exact fun _ => start
    | succ i ih =>
      intro hi
      exact advance (moves i hi) (ih (Nat.le_of_succ_le hi))
  obtain ⟨a,h⟩ := invariant d (Nat.le_refl d)
  obtain ⟨b,hb⟩ := blocked a
  obtain ⟨c,hc⟩ := h b
  exact hb c hc

/-- A common switch g applies to every bin. The destination cover need
not remember which source led to it. -/
theorem branch_merge {G D : Type} (src : A → Prop) (guard : A → G → Prop)
    (image : A → G → D) (target : D → B → C → Prop)
    (active : ∃ a, src a) (total : ∀ a, ∃ g, guard a g)
    (edges : ∀ a g, src a → guard a g → ∀ b, ∃ c, target (image a g) b c) :
    Cover target := by
  obtain ⟨a,ha⟩ := active
  obtain ⟨g,hg⟩ := total a
  exact ⟨image a g, edges a g ha hg⟩

/-- A blocker may mention fewer coordinates than the joined point.
One blocker per value and an original choice clause exclude that point. -/
theorem eliminate {D : Type} (point : Prop) (value : D → Prop)
    (choice : ∃ j, value j)
    (blocked : ∀ j, point → value j → False) : ¬ point := by
  obtain ⟨j,h⟩ := choice
  exact fun hp => blocked j hp h

/-- Read three guarded implications directly. The middle guard needs
an incoming witness for each output y. Symmetric switch tables supply
this from their ordinary outgoing choice rows. -/
def fromGuards (s u v t : A → B → C → Prop)
    (low : A → B → C → C → Prop) (mid : A → B → B → Prop) (high : A → A → Prop)
    (lo : ∀ a b c, ∃ z, low a b c z)
    (mi : ∀ a y, ∃ b, mid a b y)
    (hi : ∀ a, ∃ x, high a x)
    (first : ∀ a b c z, low a b c z → s a b c → u a b z)
    (second : ∀ a b y c, mid a b y → u a b c → v a y c)
    (third : ∀ a x b c, high a x → v a b c → t x b c) :
    Round s t where
  mid₁ := u
  mid₂ := v
  localStep := by
    intro a b c h
    obtain ⟨z,hz⟩ := lo a b c
    exact ⟨z, first a b c z hz h⟩
  incoming := by
    intro a y
    obtain ⟨b,hb⟩ := mi a y
    exact ⟨b, fun c => second a b y c hb⟩
  shared := by
    intro a
    obtain ⟨x,hx⟩ := hi a
    exact ⟨x, fun b c => third a x b c hx⟩

theorem symmetric_incoming (mid : A → B → B → Prop)
    (outgoing : ∀ a b, ∃ y, mid a b y)
    (symmetry : ∀ a b y, mid a b y → mid a y b) :
    ∀ a y, ∃ b, mid a b y := by
  intro a y
  obtain ⟨b,h⟩ := outgoing a y
  exact ⟨b,symmetry a y b h⟩

/-- If matching completions in two slices induces a translation by
step in the hidden coordinates, the discovered labels are affine.
The implementation validates both the cycle and the complete table. -/
def walk (next : A → A) (start : A) : Nat → A
  | 0 => start
  | j+1 => next (walk next start j)

theorem relabel (next : A → A) (start : A) (digit : A → Nat)
    (step p : Nat) (bounded : digit start < p)
    (translation : ∀ a, digit (next a) = (digit a + step) % p) (j : Nat) :
    digit (walk next start j) = (digit start + j * step) % p := by
  induction j with
  | zero => simp [walk, Nat.mod_eq_of_lt bounded]
  | succ j ih =>
    rw [walk, translation, ih, Nat.mod_add_mod, Nat.succ_mul, Nat.add_assoc]

/-- Boolean model of a two-way branch. If the choice of branch
does not determine a common block, the invariant does not follow. -/
theorem independent_blocks_fail :
    (∀ b : Bool, ∃ a : Bool, a = b) ∧ ¬(∃ a : Bool, ∀ b : Bool, a = b) := by
  decide

/-- Counts for full k-by-k-by-k cascades with one initial cover, a
complete k-way fork per block, then k merged destinations after each
subsequent fork. 'extra' counts rounds after the first. -/
def localPass (k : Nat) := k * (k + 1)
def middlePass (k : Nat) := localPass k + k
def fork (k : Nat) := k * (3 + k) + 1
def merge (k : Nat) := k * (1 + 2*k)
def roundSteps (k : Nat) := localPass k + middlePass k + fork k

def additions (k : Nat) : Nat → Nat
  | 0 => (1+k) + roundSteps k + 3 + (k+1)
  | n+1 => additions k n + (k * roundSteps k + merge k + 3)

def fresh (k : Nat) : Nat → Nat
  | 0 => 1+k
  | n+1 => fresh k n + k*k + k

theorem exact_steps (k extra : Nat) :
    additions k extra = 3*k^2 + 8*k + 6 + extra*(3*k^3 + 8*k^2 + 2*k + 3) := by
  induction extra with
  | zero =>
    simp only [additions, roundSteps, localPass, middlePass, fork]
    grind
  | succ n ih =>
    rw [additions, ih]
    simp only [roundSteps, localPass, middlePass, fork, merge]
    grind

theorem exact_fresh (k extra : Nat) :
    fresh k extra = 1+k + extra*(k^2+k) := by
  induction extra with
  | zero => simp [fresh]
  | succ n ih => rw [fresh, ih]; grind

theorem retired_example : additions 7 6 = 8837 ∧ fresh 7 6 = 344 := by decide

end NPFormal.ChoiceCover
