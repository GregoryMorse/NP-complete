import PositiveNaeUnique
import PositiveNaeWitnesses

set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.NaeAliases
open TripleBridge PositiveNaeAnchor PositiveNaeRows PositiveNaeDense PositiveNaeWitnesses
open ExactOnePositiveWires (Slots)

open PositiveNaeUnique

/-- Each pivotal port needs a different row, even with arbitrary shared helpers. -/
theorem pivotal {n k : Nat} (rows : List (Edge n)) (simple : ∀ e ∈ rows, Simple e)
    (w : Fin n → Bool) (sat : rows.all (eval w) = true)
    (port : Fin k → Fin n) (inj : Function.Injective port)
    (locked : ∀ i, rows.all (eval (flip w (port i))) = false) : k ≤ rows.length := by
  have sub : (List.finRange k).map port ⊆ rows.map (minority w) := by
    intro x seen
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp seen
    obtain ⟨e,mem,rejected⟩ := List.all_eq_false.mp (locked i)
    exact List.mem_map.mpr ⟨e,mem,flipped_mono w _ e (simple e mem)
      (List.all_eq_true.mp sat e mem) (Bool.eq_false_iff.mpr rejected)⟩
  have unique : ((List.finRange k).map port).Nodup :=
    (List.nodup_finRange k).map port (fun _ _ h e => h (inj e))
  simpa using unique.length_le_of_subset sub

/-- The header and any external constants must be insensitive to flips of data ports.
    There need only be one feasible word. No assumption on which rows use which pairs. -/
theorem bank_minimum {n r : Nat} (rows : List (Edge n)) (simple : ∀ e ∈ rows, Simple e)
    (w : Fin n → Bool) (sat : rows.all (eval w) = true)
    (port : Fin (2*r) → Fin n) (inj : Function.Injective port)
    (mate : Fin (2*r) → Fin (2*r)) (context : (Fin n → Bool) → Prop)
    (base : context w) (free : ∀ i, context (flip w (port i)))
    (forces : ∀ v, context v → rows.all (eval v) = true → ∀ i, v (port i) ≠ v (port (mate i))) :
    2*r ≤ rows.length := by
  apply pivotal rows simple w sat port inj
  intro i
  have ne := forces w base sat i
  have diff : port (mate i) ≠ port i := fun eq => ne (congrArg w eq.symm)
  cases h : rows.all (eval (flip w (port i)))
  · rfl
  · have other := forces _ (free i) h i
    cases a : w (port i) <;> cases b : w (port (mate i)) <;>
      simp [PositiveNaeUnique.flip,diff,a,b] at ne other

/-- On an ordinary binary interface allow either sign of each endpoint once.
    Any number of other slots are fixed while testing the two forbidden words. -/
structure Endpoints (n : Nat) where
  low : Fin n → Bool
  high : Fin n → Bool
  legal : Fin n → Bool
  stable : ∀ i, low i = high i → legal i = low i
  capacity : ∀ a b c, Simple (a,b,c) → low a ≠ high a → low b ≠ high b → low c ≠ high c →
    low a = low b → low a = low c → False

theorem binary_minimum {n : Nat} (rows : List (Edge n)) (simple : ∀ e ∈ rows, Simple e)
    (p : Endpoints n) (sat : rows.all (eval p.legal) = true)
    (lo : rows.all (eval p.low) = false) (hi : rows.all (eval p.high) = false) :
    2 ≤ rows.length := by
  match rows with
  | [] => contradiction
  | e :: _ :: _ => simp
  | [(a,b,c)] =>
    have mono (x y z : Bool) : truth false x y z = false ↔ x = y ∧ x = z := by
      cases x <;> cases y <;> cases z <;> decide
    simp only [List.all_cons,List.all_nil,Bool.and_true,eval,mono] at lo hi sat
    by_cases same : p.low a = p.high a
    · have eqb := p.stable b (lo.1.symm.trans (same.trans hi.1))
      have eqc := p.stable c (lo.2.symm.trans (same.trans hi.2))
      rw [p.stable a same,eqb,eqc,← lo.1,← lo.2] at sat
      cases h : p.low a <;> simp [h,truth,FiniteRegions.indicator] at sat
    · exact (p.capacity a b c (simple _ (by simp)) same
        (by rwa [← lo.1,← hi.1]) (by rwa [← lo.2,← hi.2]) lo.1 lo.2).elim

/-- Wides and binaries on the reference each reject at least one word. -/
theorem one_minimum {n : Nat} (rows : List (Edge n)) (w : Fin n → Bool)
    (reject : rows.all (eval w) = false) : 1 ≤ rows.length := by
  cases rows <;> simp_all

end NPFormal.NaeAliases
