import CoverCosts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover
open ClauseFrontier FiniteRegions
variable {n k : Nat}

/-- A test failing two selections also fails their union and every
subset of that union. A successful subset therefore separates them. -/
structure Packing (t : Tape n) (bad : Fin k → Fin (n+n) → Bool) : Prop where
  fits : ∀ i,chosen (bad i) ≤ n
  fails : ∀ i,¬accepts t (bad i)
  separate : ∀ i j,i≠j → ∃ v,accepts t v ∧
    ∀ a,v a=true → bad i a=true ∨ bad j a=true

theorem packing_bound {t : Tape n} {bad : Fin k → Fin (n+n) → Bool}
    (proof : Packing t bad) (ys : Tape n)
    (same : ∀ w,accepts t w ↔ accepts ys w) : k ≤ ys.length := by
  classical
  have one (i : Fin k) : ∃ q∈ys,¬meets (bad i) q := by
    apply Classical.byContradiction
    intro no
    apply proof.fails i
    exact (same _).mpr ⟨proof.fits i,fun r h => Classical.byContradiction (fun h' => no ⟨r,h,h'⟩)⟩
  let f (i : Fin k) := Classical.choose (one i)
  have pick (i : Fin k) : f i∈ys ∧ ¬meets (bad i) (f i) := Classical.choose_spec (one i)
  have unique : ((List.finRange k).map f).Nodup := by
    refine (List.nodup_finRange k).map _ ?_
    intro i j ne eq
    obtain ⟨w,ok,sub⟩ := proof.separate i j ne
    obtain ⟨a,ha,yes⟩ := ((same _).mp ok).2 _ (pick i).1
    rcases sub (label a) yes with left | right
    · exact (pick i).2 ⟨a,ha,left⟩
    · exact (pick j).2 ⟨a,eq ▸ ha,right⟩
  have incl : (List.finRange k).map f ⊆ ys := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hq
    exact (pick i).1
  simpa only [List.length_map,List.length_finRange] using unique.length_le_of_subset incl

/-- If no single label occurs in every valid selection, every test of
a nonempty equivalent predicate has at least two members. -/
theorem binary_floor {t : Tape n} (live : ∃ w, accepts t w)
    (vary : ∀ l,∃ w,accepts t w ∧ read w l=false)
    (ys : Tape n) (same : ∀ w,accepts t w ↔ accepts ys w) :
    ∀ r∈ys,2≤r.length := by
  intro r hr
  cases r with
  | nil =>
    obtain ⟨w,ok⟩ := live
    obtain ⟨l,hl,_⟩ := ((same w).mp ok).2 [] hr
    cases hl
  | cons l rest =>
    cases rest with
    | nil =>
      obtain ⟨w,ok,no⟩ := vary l
      obtain ⟨a,ha,on⟩ := ((same w).mp ok).2 [l] hr
      have eq : a=l := by simpa using ha
      rw [eq,no] at on
      contradiction
    | cons => simp

theorem binary_costs (ys : Tape n) (nonempty : 0<ys.length) (pay : ∀ r∈ys,2≤r.length) :
    2*ys.length ≤ ClauseFrontier.occurrences ys ∧ 2≤width ys := by
  refine ⟨?_,?_⟩
  · have lower := mass_le ys (fun _ => 2) List.length pay
    rw [mass_const] at lower
    exact lower
  · cases ys with
    | nil => contradiction
    | cons a xs =>
      have h := pay a List.mem_cons_self
      exact Nat.le_trans h (Nat.le_max_left _ _)

end NPFormal.PairedCover
