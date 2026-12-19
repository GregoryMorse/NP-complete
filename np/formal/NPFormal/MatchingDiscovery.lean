import NPFormal.ComponentHall
import NPFormal.BinaryHall
import NPFormal.ModularSweep

set_option autoImplicit false
set_option warningAsError true

/-! Sufficient certificates for matching constraints. Discovery of a
cut, a row partition or an implication path is outside the trusted
premises. No claim about the maximality of the discovered matching is
needed to check the obstruction. -/

namespace NPFormal.MatchingDiscovery

variable {L : Type} {k : Nat}

/-- A directed path uses one binary implication at each step. -/
inductive Path (arc : L → L → Prop) : L → L → Prop where
  | here (a : L) : Path arc a a
  | extend {a b c : L} : Path arc a b → arc b c → Path arc a c

theorem reach {arc : L → L → Prop} {a b : L} (p : Path arc a b)
    (holds : L → Prop) (edge : ∀ u v, arc u v → holds u → holds v) :
    holds a → holds b := by
  induction p with
  | here => exact id
  | extend _ h ih => exact fun ha => edge _ _ h (ih ha)

/-- Root-false literals may be discarded, and the remaining alternatives
only need forward paths to their representatives. -/
theorem normalize {arc : L → L → Prop} (holds : L → Prop)
    (edge : ∀ u v, arc u v → holds u → holds v)
    (raw active : L → Prop) (row : ∃ x, raw x ∧ holds x)
    (cover : ∀ x, raw x → ¬ holds x ∨ ∃ y, active y ∧ Path arc x y) :
    ∃ y, active y ∧ holds y := by
  obtain ⟨x, hx, live⟩ := row
  rcases cover x hx with dead | ⟨y, hy, p⟩
  · exact False.elim (dead live)
  · exact ⟨y, hy, reach p holds edge live⟩

theorem impliedHall (owns : Fin (k+1) → L → Prop) (holds : L → Prop)
    (slot : L → Fin k) (arc : L → L → Prop) (neg : L → L)
    (edge : ∀ u v, arc u v → holds u → holds v)
    (opposite : ∀ x, holds (neg x) → ¬ holds x)
    (demand : ∀ i, ∃ a, owns i a ∧ holds a)
    (paths : ∀ i j a b, i ≠ j → owns i a → owns j b → slot a = slot b →
      Path arc a (neg b)) : False := by
  apply ComponentHall.witness owns holds slot demand
  intro i j a b ne ha hb eq aTrue bTrue
  exact opposite b (reach (paths i j a b ne ha hb eq) holds edge aTrue) bTrue

open ModularSweep

/-- If every boundary choice is false, every row contributes exactly one
internal incidence. Each selected internal edge contributes twice. -/
theorem oddExit {V E : Type} (vs : List V) (es : List E)
    (inside : V → E → Nat) (exit : Prop)
    (odd : ¬ 2 ∣ vs.length)
    (closed : ¬ exit → ∀ v, total es (inside v) = 1)
    (paired : ∀ e, 2 ∣ total vs (fun v => inside v e)) : exit := by
  exact Classical.byContradiction fun none =>
    impossible vs es 2 inside (closed none) paired odd

/-- A cut of k vertices cannot service k+1 disjoint odd components.
A cell may have any number of incident edges, including zero. -/
theorem tutte {V E : Type}
    (vs : Fin (k+1) → List V) (es : Fin (k+1) → List E)
    (inside : Fin (k+1) → V → E → Nat)
    (boundary : Fin (k+1) → Fin k → L → Prop) (holds : L → Prop)
    (odd : ∀ i, ¬ 2 ∣ (vs i).length)
    (closed : ∀ i, (¬ ∃ j a, boundary i j a ∧ holds a) →
      ∀ v, total (es i) (inside i v) = 1)
    (paired : ∀ i e, 2 ∣ total (vs i) (fun v => inside i v e))
    (exclusive : ∀ i r j a b, boundary i j a → boundary r j b →
      holds a → holds b → i = r) : False := by
  apply HallPrefix.rectangle (n := k) (fun i j => ∃ a, boundary i j a ∧ holds a)
  · intro i
    exact oddExit (vs i) (es i) (inside i) _ (odd i) (closed i) (paired i)
  · intro i r j a b
    obtain ⟨x, hx, tx⟩ := a
    obtain ⟨y, hy, ty⟩ := b
    exact exclusive i r j x y hx hy tx ty

/-- Internal edge updates cost two four-clause prefix definitions, eight
clauses per rotated cut, and eight clauses per visited row except for two
saved guards at each endpoint. The distance is positive. -/
def updateCost (d : Nat) := 2*4 + 8*d + (8*(d+1)-4)

def sweepCost (n : Nat) (spans : List Nat) :=
  2*(n+1) + n + 4*n + total spans updateCost + n + 1

theorem updateSum (ds : List Nat) :
    total ds updateCost = 16*ds.sum + 12*ds.length := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change updateCost d + total ds updateCost = _
    rw [ih, List.sum_cons, List.length_cons]
    unfold updateCost
    omega

/-- Singletons reuse their existing row ID and bypass this sweep. -/
theorem sweepExact (n : Nat) (ds : List Nat) :
    sweepCost n ds = 8*n + 3 + 16*ds.sum + 12*ds.length := by
  unfold sweepCost
  rw [updateSum]
  omega

/-- For a nonempty cut, each component adds one implication per
boundary edge, then one more per earlier component. -/
def grouping (k : Nat) (exits : List Nat) :=
  k*(k+1) + (k+1) + k*BinaryHall.pairs (k+1) +
    total exits.zipIdx (fun pair => pair.1 * (pair.2 + 1))

def tailCost (k : Nat) (exits : List Nat) :=
  grouping k exits + HallPrefix.additions k

theorem tailExact (k : Nat) (exits : List Nat) :
    6 * tailCost k exits + (9*k^2 + 4*k) =
      25*k^3 + 6*((k+1)^2 + total exits.zipIdx (fun p => p.1 * (p.2+1))) := by
  unfold tailCost grouping
  have pair := BinaryHall.pairs_exact k
  have hall := HallPrefix.exact_steps k
  grind

example : 2 * sweepCost 3 [1,2,1] + tailCost 1 [3,3] = 269 := by decide
example : 3 * sweepCost 3 [1,2,1] + tailCost 2 [6,6,6] = 452 := by decide

end NPFormal.MatchingDiscovery
