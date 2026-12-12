import TripleSizes
import NPFormal.FiniteRegions

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.TripleMinimum
open FiniteRegions (mass)
open TripleBridge

abbrev Word := Fin 3 → Bool
abbrev Clause := List (Literal 3)

def bits (code : Fin 8) : Word := fun i => code.val.testBit i.val

def flip (u : Word) (i : Fin 3) : Word := fun j => if j = i then !(u j) else u j

def good (exact : Bool) (u : Word) : Bool := truth exact (u 0) (u 1) (u 2)

def critical (exact : Bool) : List (Fin 8) := if exact then [0,3,5,6] else [0,7]

def needed (exact : Bool) (u : Fin 8) : List (Fin 3) :=
  if !exact || u == 0 then [0,1,2]
  else (List.finRange 3).filter (bits u)

def hit (row : Clause) (w : Word) : Bool := row.any (fun a => a.eval w)

def ExactOn (exact : Bool) (rows : List Clause) : Prop :=
  ∀ w, (rows.all fun row => hit row w) = good exact w

private theorem fault (exact : Bool) :
    ∀ u ∈ critical exact, good exact (bits u) = false := by cases exact <;> decide

private theorem needed_nodup (exact : Bool) :
    ∀ u ∈ critical exact, (needed exact u).Nodup := by cases exact <;> decide

private theorem neighbor (exact : Bool) :
    ∀ u ∈ critical exact, ∀ j ∈ needed exact u, good exact (flip (bits u) j) = true := by
  cases exact <;> decide

private def between (u v w : Word) : Prop := ∀ j, w j = u j ∨ w j = v j

private instance (u v w : Word) : Decidable (between u v w) := by
  unfold between
  infer_instance

private theorem interpolates (exact : Bool) :
    ∀ u ∈ critical exact, ∀ v ∈ critical exact, u ≠ v →
      (List.finRange 8).any (fun b => good exact (bits b) && decide (between (bits u) (bits v) (bits b))) = true := by
  cases exact <;> decide

private theorem noMix {u v w : Word} {row : Clause}
    (mix : between u v w) (a : hit row u = false) (b : hit row v = false) :
    hit row w = false := by
  apply List.any_eq_false.mpr
  intro l present goodHit
  have ha := List.any_eq_false.mp a l present
  have hb := List.any_eq_false.mp b l present
  rcases mix l.index with same | same
  · exact ha (by simpa [Literal.eval, ← same] using goodHit)
  · exact hb (by simpa [Literal.eval, ← same] using goodHit)

private theorem holds_all {exact : Bool} {rows : List Clause} (faithful : ExactOn exact rows)
    {u : Word} (allowed : good exact u = true) {c : Clause} (present : c ∈ rows) : hit c u = true :=
  List.all_eq_true.mp ((faithful u).trans allowed) c present

private theorem only_one {exact : Bool} {rows : List Clause} (faithful : ExactOn exact rows)
    {u v : Fin 8} (hu : u ∈ critical exact) (hv : v ∈ critical exact)
    {row : Clause} (hr : row ∈ rows) (a : hit row (bits u) = false) (b : hit row (bits v) = false) :
    u = v := by
  by_cases same : u = v
  · exact same
  · obtain ⟨mid, _, hm⟩ := List.any_eq_true.mp (interpolates exact u hu v hv same)
    obtain ⟨passes, bt⟩ := Bool.and_eq_true_iff.mp hm
    have bad := noMix (of_decide_eq_true bt) a b
    have passesRow := holds_all faithful passes hr
    rw [bad] at passesRow
    contradiction

private theorem coordinate_present {row : Clause} {u : Word} {j : Fin 3}
    (blocked : hit row u = false) (allowed : hit row (flip u j) = true) : j ∈ row.map Literal.index := by
  obtain ⟨a, found, ha⟩ := List.any_eq_true.mp allowed
  have unavailable := List.any_eq_false.mp blocked a found
  have eq : a.index = j := by
    by_cases h : a.index = j
    · exact h
    · exact (unavailable (by simpa [Literal.eval, flip, h] using ha)).elim
  exact List.mem_map.mpr ⟨a, found, eq⟩

private theorem lower_width {exact : Bool} {rows : List Clause} (faithful : ExactOn exact rows)
    {u : Fin 8} (hu : u ∈ critical exact) {row : Clause} (hr : row ∈ rows)
    (blocked : hit row (bits u) = false) : (needed exact u).length ≤ row.length := by
  have all : needed exact u ⊆ row.map Literal.index := fun j hj =>
    coordinate_present blocked (holds_all faithful (neighbor exact u hu j hj) hr)
  simpa only [List.length_map] using (needed_nodup exact u hu).length_le_of_subset all

private theorem hits_missing {exact : Bool} {rows : List Clause} (faithful : ExactOn exact rows)
    {u : Fin 8} (hu : u ∈ critical exact) : ∃ c ∈ rows, hit c (bits u) = false := by
  obtain ⟨c, present, blocked⟩ := List.all_eq_false.mp ((faithful _).trans (fault exact _ hu))
  exact ⟨c,present,Bool.eq_false_iff.mpr blocked⟩

private theorem select_mass {α : Type} (xs : List α) (m : α → Nat) (test : α → Bool) :
    mass xs (fun x => if test x then m x else 0) = mass (xs.filter test) m := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases h : test a <;> simp [mass, h] at * <;> omega

private theorem member_cost {α : Type} {xs : List α} (weight : α → Nat) {a : α}
    (found : a ∈ xs) : weight a ≤ mass xs weight := by
  induction xs with
  | nil => simp at found
  | cons b xs ih =>
      change weight a ≤ weight b + mass xs weight
      rcases List.mem_cons.mp found with rfl | later
      · omega
      · have := ih later
        omega

private theorem charge {exact : Bool} {rows : List Clause} (faithful : ExactOn exact rows)
    (weight : Fin 8 → Nat) (cap : Clause → Nat)
    (localBound : ∀ u ∈ critical exact, ∀ r ∈ rows, hit r (bits u) = false → weight u ≤ cap r) :
    mass (critical exact) weight ≤ mass rows cap := by
  let cost := fun (u : Fin 8) (r : Clause) => if !hit r (bits u) then weight u else 0
  have lower : mass (critical exact) weight ≤ mass (critical exact) (fun u => mass rows (cost u)) := by
    apply FiniteRegions.mass_le
    intro u hu
    obtain ⟨c,present,blocked⟩ := hits_missing faithful hu
    simpa [cost, blocked] using member_cost (cost u) present
  apply Nat.le_trans lower
  rw [FiniteRegions.mass_swap]
  apply FiniteRegions.mass_le
  intro r hr
  change mass (critical exact) (fun u => if !hit r (bits u) then weight u else 0) ≤ cap r
  rw [select_mass]
  let blocked := (critical exact).filter (fun u => !hit r (bits u))
  have distinct : (critical exact).Nodup := by cases exact <;> decide
  have bd : blocked.Nodup := distinct.filter _
  have atMost {a b : Fin 8} (ha : a ∈ blocked) (hb : b ∈ blocked) : a = b := by
    obtain ⟨h1,b1⟩ := List.mem_filter.mp ha
    obtain ⟨h2,b2⟩ := List.mem_filter.mp hb
    exact only_one faithful h1 h2 hr (by simpa using b1) (by simpa using b2)
  change mass blocked weight ≤ cap r
  cases h : blocked with
  | nil => exact Nat.zero_le _
  | cons a as =>
    cases as with
    | nil =>
      have mem : a ∈ blocked := by rw [h]; simp
      obtain ⟨seen, rejected⟩ := List.mem_filter.mp mem
      simpa [mass] using localBound a seen r hr (by simpa using rejected)
    | cons b bs =>
      have same := atMost (a := a) (b := b) (by rw [h]; simp) (by rw [h]; simp)
      subst b
      simp [h, List.nodup_cons] at bd

/-- No extra coordinates and the entire three-port truth relation is fixed.
    Rows may have any width and may contain duplicates or opposite literals. -/
theorem exact_local_minimum (exact : Bool) (rows : List Clause) (faithful : ExactOn exact rows) :
    (if exact then 4 else 2) ≤ rows.length ∧
      (if exact then 9 else 6) ≤ (rows.map List.length).sum ∧
      3 ≤ ClauseCosts.width rows := by
  have count := charge faithful (fun _ => 1) (fun _ => 1) (by simp)
  have size := charge faithful (fun u => (needed exact u).length) List.length
    (fun _ hu _ hr bad => lower_width faithful hu hr bad)
  have countEq : (mass (critical exact) fun _ => 1) = if exact then 4 else 2 := by cases exact <;> rfl
  have sizeEq : mass (critical exact) (fun u => (needed exact u).length) = if exact then 9 else 6 := by
    cases exact <;> rfl
  rw [sizeEq] at size
  refine ⟨by simpa [countEq, FiniteRegions.mass_const] using count, size, ?_⟩
  have zero : 0 ∈ critical exact := by cases exact <;> decide
  obtain ⟨row,present,blocked⟩ := hits_missing faithful zero
  have lower := lower_width faithful zero present blocked
  have three : (needed exact 0).length = 3 := by cases exact <;> decide
  rw [three] at lower
  exact Nat.le_trans lower ((ClauseCosts.width_le rows _).mp (Nat.le_refl _) row present)

def canonical : Triple 3 := ⟨⟨0,true⟩,⟨1,true⟩,⟨2,true⟩⟩

theorem canonical_attains (exact : Bool) :
    ExactOn exact (localRows exact canonical) ∧
      (localRows exact canonical).length = (if exact then 4 else 2) ∧
      ((localRows exact canonical).map List.length).sum = (if exact then 9 else 6) ∧
      ClauseCosts.width (localRows exact canonical) = 3 := by
  refine ⟨?_, ?_⟩
  · intro w
    exact row_semantics exact canonical w
  · cases exact <;> exact ⟨rfl,rfl,rfl⟩

end NPFormal.TripleMinimum
