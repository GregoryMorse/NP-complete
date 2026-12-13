import PaletteOR
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

namespace ColorPath
open NPFormal
open PaletteOR (Color bit)

def state (x : Bool) : Color := if x then 2 else 1
def middle (a b : Bool) : Color := if b then 0 else if a then 1 else 2

/-- All three output colors are legal candidates before adding these five edges. -/
theorem transition : ∀ (a b : Bool) (x y : Color),
    (state a≠x ∧ bit b≠x ∧ bit b≠y ∧ 0≠y ∧ x≠y) ↔
    (x=middle a b ∧ y=state (a || b)) := by decide

namespace Cell

inductive V (A : Type) where
  | pin : Color → V A
  | prior | input | out
  | aux : A → V A

variable {A : Type}
abbrev Edge (A : Type) := V A × V A

def value (s x y : Color) (f : A → Color) : V A → Color
  | .pin c => c
  | .prior => s
  | .input => x
  | .out => y
  | .aux j => f j

def Valid (es : List (Edge A)) (w : V A → Color) : Prop :=
  ∀ e∈es, w e.1 ≠ w e.2

def Implements (es : List (Edge A)) : Prop :=
  ∀ (a b : Bool) (y : Color), (∃ h, Valid es (value (state a) (bit b) y h)) ↔ y=state (a || b)

def hit (w : V A → Color) (e : Edge A) : Nat := if w e.1 = w e.2 then 1 else 0
def mass (es : List (Edge A)) (w : V A → Color) := (es.map (hit w)).sum

theorem positive (es : List (Edge A)) (w : V A → Color) (no : ¬ Valid es w) : 1 ≤ mass es w := by
  induction es with
  | nil => exact False.elim (no (by simp [Valid]))
  | cons e es ih =>
    simp only [mass,List.map_cons,List.sum_cons]
    by_cases h : w e.1=w e.2
    · simp [hit,h]
    · have h' : ¬Valid es w := fun ok => no (by simpa [Valid,h] using ok)
      exact Nat.le_trans (ih h') (Nat.le_add_left _ _)

def swap (x : Color) : Color := if x=0 then 2 else if x=2 then 0 else 1

/-- Charge three errors twice, and three more once. The helper colors come
    from just two legal extensions. -/
def bill (g j : A → Color) (e : Edge A) : Nat :=
  2*hit (value 2 0 1 g) e + 2*hit (value 1 0 2 j) e + 2*hit (value 1 0 2 g) e +
    hit (value 1 0 0 g) e + hit (value 1 1 1 (fun _ => 0)) e +
    hit (value 1 1 0 (fun i => swap (j i))) e

/-- Collapse all auxiliary vertices with the same pair of colors. -/
abbrev Kind := V (Color × Color)

def kind (g j : A → Color) : V A → Kind
  | .pin c => .pin c
  | .prior => .prior
  | .input => .input
  | .out => .out
  | .aux i => .aux (g i,j i)

theorem localBound (u v : Kind)
    (a : value 1 0 1 Prod.fst u≠value 1 0 1 Prod.fst v)
    (b : value 1 1 2 Prod.snd u≠value 1 1 2 Prod.snd v) :
    bill Prod.fst Prod.snd (u,v) ≤ 2 := by
  revert a b
  rcases u with c|_|_|_|⟨r,s⟩ <;> rcases v with d|_|_|_|⟨t,z⟩ <;> decide +revert

theorem bound (g j : A → Color) (e : Edge A)
    (a : value 1 0 1 g e.1≠value 1 0 1 g e.2)
    (b : value 1 1 2 j e.1≠value 1 1 2 j e.2) : bill g j e ≤ 2 := by
  have q := localBound (kind g j e.1) (kind g j e.2)
  obtain ⟨u,v⟩ := e
  cases u <;> cases v <;> exact q a b

def total (es : List (Edge A)) (g j : A → Color) : Nat :=
  2*mass es (value 2 0 1 g) + 2*mass es (value 1 0 2 j) + 2*mass es (value 1 0 2 g) +
    mass es (value 1 0 0 g) + mass es (value 1 1 1 (fun _ => 0)) +
    mass es (value 1 1 0 (fun i => swap (j i)))

theorem cap (es : List (Edge A)) (g j : A → Color)
    (a : Valid es (value 1 0 1 g)) (b : Valid es (value 1 1 2 j)) :
    total es g j ≤ 2*es.length := by
  induction es with
  | nil => simp [total,mass]
  | cons e es ih =>
    have prev := ih (fun f h => a f (List.mem_cons_of_mem _ h))
      (fun f h => b f (List.mem_cons_of_mem _ h))
    have top := bound g j e (a e List.mem_cons_self) (b e List.mem_cons_self)
    simp only [total,mass,bill,List.map_cons,List.sum_cons,List.length_cons] at prev top ⊢
    omega

theorem minimum (es : List (Edge A)) (ok : Implements es) : 5 ≤ es.length := by
  obtain ⟨g,hg⟩ := (ok false false 1).mpr rfl
  obtain ⟨j,hj⟩ := (ok false true 2).mpr rfl
  have upper := cap es g j hg hj
  have wrong (a b : Bool) (c : Color) (bad : c≠state (a || b)) (f : A → Color) :=
    positive es (value (state a) (bit b) c f) (fun good => bad ((ok a b c).mp ⟨f,good⟩))
  have p := wrong true false 1 (by decide) g
  have q := wrong false false 2 (by decide) j
  have r := wrong false false 2 (by decide) g
  have t := wrong false false 0 (by decide) g
  have u := wrong false true 1 (by decide) (fun _ => 0)
  have v := wrong false true 0 (by decide) (fun i => swap (j i))
  simp only [state,bit,total,ite_true,Bool.false_eq_true,ite_false] at p q r t u v upper
  omega

end Cell
end ColorPath
