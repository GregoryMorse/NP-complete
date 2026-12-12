import IsolatedAssignment
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PairedCover
open ClauseFrontier FiniteRegions MaxSatBridge

/-- The antichain cannot use more rows or more incidences than its
input after adding one pair per declared variable. -/
theorem raw_bound (p : CNF) :
    Smaller (supports p) (raw p) := by
  refine allocation _ _ Eq (clean_support p) (reduce_spec _).2.2 ?_ ?_ ?_
  · exact fun r hr => ⟨r,(reduce_spec _).1 hr,rfl⟩
  · exact fun r _ _ _ h => h ▸ (fun _ x => x : r⊆r)
  · exact fun _ _ _ _ _ _ a b => a.trans b.symm

theorem narrow {n : Nat} (xs : Tape n) : width xs ≤ 2 ↔ ∀ r∈xs,r.length≤2 := by
  induction xs with
  | nil => simp [width]
  | cons r rs ih =>
    change max r.length (width rs)≤2 ↔ _
    simp only [List.forall_mem_cons,←ih]
    omega

theorem binary_upper (p : CNF) (binary : ∀ r∈p.clauses,r.length≤2) :
    (supports p).length ≤ p.clauses.length+p.n ∧
    ClauseFrontier.occurrences (supports p) ≤ 2*(p.clauses.length+p.n) ∧ width (supports p)≤2 := by
  have short := raw_dominance p
  have high := (raw_bound p).count
  simp only [raw,List.length_append,List.length_map,List.length_finRange] at high
  have cnt := short.count
  have num : (supports p).length ≤ p.clauses.length+p.n := by omega
  have wid := Nat.le_trans short.widest ((narrow _).mpr binary)
  have each (r : Row p.n) (h : r∈supports p) : r.length ≤ 2 := by
    rcases List.mem_append.mp ((reduce_spec (raw p)).1 h) with old | guard
    · exact (narrow _).mp wid r old
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp guard
    exact Nat.le_refl _
  have massLe : ClauseFrontier.occurrences (supports p)≤2*(supports p).length :=
    mass_le_const _ List.length _ each
  exact ⟨num,Nat.le_trans massLe (Nat.mul_le_mul_left 2 num),(narrow _).mpr each⟩

/-- Applies to any flexible CNF with an isolated model that meets the
binary row budget. Even competitors using wider tests must pay these costs. -/
theorem isolated_optimum (p : CNF) (a : Fin p.n → Bool) (sat : p.Satisfied a)
    (iso : ∀ i,¬p.Satisfied (ClauseFrontier.flip a i)) (flex : Flexible p)
    (pos : 0<p.n) (size : p.clauses.length≤p.n) (binary : ∀ r∈p.clauses,r.length≤2) :
    (supports p).length=2*p.n ∧ ClauseFrontier.occurrences (supports p)=4*p.n ∧
    width (supports p)=2 ∧
    ∀ ys : Tape p.n, (∀ w,accepts (supports p) w ↔ accepts ys w) →
      2*p.n ≤ ys.length ∧ 4*p.n ≤ ClauseFrontier.occurrences ys ∧ 2≤width ys := by
  have bound := isolated_bound p a sat iso flex
  have low := bound _ (fun _ => Iff.rfl)
  obtain ⟨num,cost,wid⟩ := binary_upper p binary
  refine ⟨by have := low.1; omega,by have := low.2.1; omega,Nat.le_antisymm wid (low.2.2 pos),?_⟩
  intro ys same
  obtain ⟨count,cost,widest⟩ := bound ys same
  exact ⟨count,cost,widest pos⟩

namespace Cycle
variable {n : Nat}

def nextSlot (i : Fin n) : Fin n :=
  if h : i.val+1<n then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

theorem different (large : 2≤n) (i : Fin n) : nextSlot i≠i := by
  intro eq
  have h := congrArg Fin.val eq
  unfold nextSlot at h
  split at h <;> simp only at h <;> omega

def implication (i : Fin n) : Row n := [⟨i,false⟩,⟨nextSlot i,true⟩]
abbrev ring (n : Nat) : CNF := ⟨n,(List.finRange n).map implication⟩

theorem constants (b : Bool) : (ring n).Satisfied (fun _ => b) := by
  apply (all_hits _ _).mpr
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  cases b <;> simp [implication,hit,Literal.eval]

theorem flexible : Flexible (ring n) := by
  intro l
  exact ⟨_,constants (!l.positive),by cases h : l.positive <;> simp [Literal.eval,h]⟩

theorem isolated (large : 2≤n) (i : Fin n) :
    ¬(ring n).Satisfied (ClauseFrontier.flip (fun _ => false) i) := by
  intro sat
  have yes := (all_hits _ _).mp sat (implication i)
    (List.mem_map_of_mem (List.mem_finRange i))
  simp [hit,implication,Literal.eval,ClauseFrontier.flip,different large i] at yes

theorem minimum (large : 2≤n) :
    (supports (ring n)).length=2*n ∧ ClauseFrontier.occurrences (supports (ring n))=4*n ∧
    width (supports (ring n))=2 ∧
    ∀ ys : Tape n, (∀ w,accepts (supports (ring n)) w ↔ accepts ys w) →
      2*n ≤ ys.length ∧ 4*n ≤ ClauseFrontier.occurrences ys ∧ 2≤width ys := by
  refine isolated_optimum (ring n) _ (constants false) (isolated large) flexible
    (by change 0<n; omega) (by simp [ring]) ?_
  intro r hr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact Nat.le_refl _

end Cycle
end NPFormal.PairedCover
