import Std

set_option autoImplicit false
set_option warningAsError true

/-! Semantics of the fresh XOR chain used by Atlas SAT's projected parity compiler.
The input is a list of *values* of independent coordinates, in table order.
The proof concerns the transformation, with no bound on table width.
LRAT hint indexing, scheduling and the implementation are checked separately. -/

namespace NPFormal.ProjectedParity

def parity : List Bool → Bool
  | [] => false
  | x :: xs => x ^^ parity xs

theorem combine (a b : Bool) (xs : List Bool) :
    parity (a :: b :: xs) = parity ((a ^^ b) :: xs) := by
  simp only [parity]
  cases a <;> cases b <;> cases parity xs <;> rfl

/-- Negating selected coordinates adds the parity of the sign mask. -/
theorem signed_coordinates (xs : List (Bool × Bool)) :
    parity (xs.map (fun p => p.1 ^^ p.2)) =
      (parity (xs.map Prod.fst) ^^ parity (xs.map Prod.snd)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [List.map_cons, parity, ih]
    cases p.1 <;> cases p.2 <;> cases parity (xs.map Prod.fst) <;>
      cases parity (xs.map Prod.snd) <;> rfl

/-- The extension is a definition, including both polarities of z. -/
def gate (a b z : Bool) : Prop :=
  (z = false ∨ a = true ∨ b = true) ∧
  (z = false ∨ a = false ∨ b = false) ∧
  (z = true ∨ a = false ∨ b = true) ∧
  (z = true ∨ a = true ∨ b = false)

theorem gate_iff (a b z : Bool) : gate a b z ↔ z = (a ^^ b) := by
  unfold gate
  cases a <;> cases b <;> cases z <;> decide

/-- For each fixed tail there is one forbidden point. -/
theorem forbidden (a rhs : Bool) (xs : List Bool) :
    parity (a :: xs) ≠ rhs ↔ a = !(rhs ^^ parity xs) := by
  simp only [parity]
  cases a <;> cases rhs <;> cases parity xs <;> decide

/-- Under a forbidden shortened valuation, either branch on a recovers
the forced b and an original forbidden valuation. -/
theorem lift_forbidden (a b z rhs : Bool) (xs : List Bool)
    (link : gate a b z) (bad : parity (z :: xs) ≠ rhs) :
    b = (z ^^ a) ∧ parity (a :: b :: xs) ≠ rhs := by
  rw [gate_iff] at link
  subst z
  rw [combine]
  exact ⟨by cases a <;> cases b <;> rfl, bad⟩

/-- A fresh variable is appended to the witness for each split.
The residual ternary table uses the last such variable. -/
def witness : List Bool → List Bool
  | a :: b :: c :: d :: rest =>
    (a ^^ b) :: witness ((a ^^ b) :: c :: d :: rest)
  | _ => []
termination_by xs => xs.length

def accepts (rhs : Bool) : List Bool → List Bool → Prop
  | a :: b :: c :: d :: rest, zs =>
    ∃ z more, zs = z :: more ∧ gate a b z ∧ accepts rhs (z :: c :: d :: rest) more
  | xs, zs => zs = [] ∧ parity xs = rhs
termination_by xs _ => xs.length

/-- Projecting the chained formula onto the old variables is parsimonious. -/
theorem accepts_iff (rhs : Bool) (xs zs : List Bool) :
    accepts rhs xs zs ↔ zs = witness xs ∧ parity xs = rhs := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] => simp [accepts, witness]
  | a :: b :: c :: d :: rest =>
    rw [accepts, witness, combine]
    constructor
    · rintro ⟨z, more, rfl, link, tail⟩
      rw [gate_iff] at link
      subst z
      obtain ⟨hz, hp⟩ := (accepts_iff rhs _ more).mp tail
      exact ⟨by rw [hz], hp⟩
    · rintro ⟨rfl, hp⟩
      exact ⟨_, _, rfl, (gate_iff _ _ _).mpr rfl, (accepts_iff rhs _ _).mpr ⟨rfl, hp⟩⟩
termination_by xs.length

theorem witness_length (xs : List Bool) : (witness xs).length = xs.length - 3 := by
  match xs with
  | [] | [_] | [_, _] | [_, _, _] => simp [witness]
  | a :: b :: c :: d :: rest =>
    rw [witness, List.length_cons, witness_length]
    simp
termination_by xs.length

/-- All assignments on the coordinates after the leading bit. -/
def tails : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (tails n).map (false :: ·) ++ (tails n).map (true :: ·)

theorem mem_tails (n : Nat) (xs : List Bool) :
    xs ∈ tails n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [tails]
  | succ n ih =>
    cases xs with
    | nil => simp [tails]
    | cons x xs => cases x <;> simp [tails, ih]

theorem tails_unique (n : Nat) : (tails n).Nodup := by
  induction n with
  | zero => simp [tails]
  | succ n ih =>
    rw [tails, List.nodup_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.mpr (ih.imp (by simp))
    · exact List.pairwise_map.mpr (ih.imp (by simp))
    · simp

theorem tails_length (n : Nat) : (tails n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tails, ih, Nat.pow_succ, Nat.mul_two]

def points (rhs : Bool) (n : Nat) : List (List Bool) :=
  (tails n).map fun xs => (!(rhs ^^ parity xs)) :: xs

theorem points_exact (rhs : Bool) (n : Nat) (xs : List Bool) :
    xs ∈ points rhs n ↔ xs.length = n+1 ∧ parity xs ≠ rhs := by
  cases xs with
  | nil => simp [points]
  | cons a xs =>
    rw [forbidden]
    simp only [points, List.mem_map, mem_tails, List.cons.injEq, List.length_cons,
      Nat.succ.injEq]
    constructor
    · rintro ⟨ys, eq, bit, rfl⟩
      exact ⟨eq, bit.symm⟩
    · rintro ⟨eq, bit⟩
      exact ⟨xs, eq, bit.symm, rfl⟩

theorem points_unique (rhs : Bool) (n : Nat) : (points rhs n).Nodup := by
  unfold points
  apply List.pairwise_map.mpr
  apply (tails_unique n).imp
  intro xs ys ne same
  exact ne (List.cons.inj same).2

theorem points_length (rhs : Bool) (n : Nat) : (points rhs n).length = 2^n := by
  simp [points, tails_length]

/-- At width n + 4, pay four definitions plus two RUP additions for
each of the 2^(n+2) possible tails of a shortened forbidden point. -/
def additions (rhs : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => additions rhs n + 4 + 2 * (points rhs (n+2)).length

theorem additions_exact (rhs : Bool) (n : Nat) :
    additions rhs n + 8 = 4*n + 2^(n+3) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [additions, points_length, show n+1+3 = n+3+1 by omega, Nat.pow_succ 2 (n+3)]
    rw [show 2^(n+3) = 2^(n+2) * 2 by rw [Nat.pow_succ]] at ih ⊢
    omega

end NPFormal.ProjectedParity
