import DeletionCyclePrune
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCycleCNF
open DeletionCycleSearch DeletionCycleGraph DeletionCyclePrune

def order {s : Nat} : List (Fin s) → List (Fin s) → Ordering :=
  compareLex (compareOn List.length) compare

def ordered {s : Nat} (rows : Rows s) : Rows s :=
  rows.eraseDups.mergeSort (fun a b => (order a b).isLE)

theorem ordered_mem {s : Nat} (rows : Rows s) (r : List (Fin s)) :
    r∈ordered rows ↔ r∈rows :=
  (List.mergeSort_perm _ _).mem_iff.trans List.mem_eraseDups

theorem ordered_lengths {s : Nat} (rows : Rows s) :
    (ordered rows).Pairwise (fun a b => a.length≤b.length) := by
  have trans (a b c : List (Fin s)) (ab : (order a b).isLE) (bc : (order b c).isLE) : (order a c).isLE := by
    unfold order at *
    exact Std.TransCmp.isLE_trans ab bc
  have total (a b : List (Fin s)) : (order a b).isLE || (order b a).isLE := by
    by_cases left : (order a b).isLE
    · simp [left]
    · unfold order at *
      have right := Std.OrientedCmp.lt_of_not_isLE left
      simp [right]
  have sized (a b : List (Fin s)) (h : (order a b).isLE) : a.length≤b.length := by
    unfold order compareLex compareOn at h
    exact Std.isLE_compare.mp (Ordering.isLE_then_iff_and.mp h).1
  exact (List.pairwise_mergeSort trans total rows.eraseDups).imp (sized _ _)

def minimal {s : Nat} (rows : Rows s) : Rows s := pruneInto [] (ordered rows)

theorem minimal_spec {s : Nat} (rows : Rows s) :
    minimal rows⊆rows ∧ ∀ r∈rows,∃ q∈minimal rows,q⊆r := by
  have law := prune_spec [] (ordered rows)
  constructor
  · intro r h
    exact (ordered_mem rows r).mp (law.1 h)
  · intro r mem
    exact law.2 r ((ordered_mem rows r).mpr mem)

theorem minimum_antichain {s : Nat} (rows : Rows s) (simple : ∀ r∈rows,r.Nodup) :
    DeletionBlockerOptimum.Antichain (minimal rows) := by
  have good := prune_antichain [] (ordered rows) List.Pairwise.nil (ordered_lengths rows)
    (fun r h => simple r ((ordered_mem rows r).mp h))
  have unique : (minimal rows).Nodup := good.imp (fun before equal => by
    cases equal
    exact before.1 (fun _ found => found))
  exact ⟨unique,fun r h => simple r ((minimal_spec rows).1 h),fun _ ha _ hb sub => pairwise_minimal good ha hb sub⟩

def cycleRows {n : Nat} (kind : Kind) (es : Edges n) : Option (Rows (slots n es.length kind)) :=
  (rawRows kind es).map minimal

theorem exhausted {n : Nat} (kind : Kind) (es : Edges n) :
    cycleRows kind es=none ↔ rawRows kind es=none := by
  cases h : rawRows kind es <;> simp [cycleRows,h]

theorem rows_certificate {n : Nat} (kind : Kind) (es : Edges n) {kept : Rows (slots n es.length kind)}
    (resolved : cycleRows kind es=some kept) :
    DeletionBlockerOptimum.Antichain kept ∧
      (∀ r∈kept,Eligible (adjacency kind es) kind r) ∧
      (∀ r,Eligible (adjacency kind es) kind r → ∃ q∈kept,q⊆r) := by
  cases h : rawRows kind es with
  | none => simp [cycleRows,h] at resolved
  | some raw =>
    have same : minimal raw=kept := by simpa [cycleRows,h] using resolved
    subst kept
    have inventory := raw_complete kind es h
    have law := minimal_spec raw
    exact ⟨minimum_antichain raw (fun r mem => eligible_nodup es kind r ((inventory r).mp mem)),
      fun r hit => (inventory r).mp (law.1 hit),fun r good => law.2 r ((inventory r).mpr good)⟩

theorem output_bounds {n : Nat} (kind : Kind) (es : Edges n) {kept : Rows (slots n es.length kind)}
    (resolved : cycleRows kind es=some kept) :
    let s := slots n es.length kind
    let clauses := DeletionObstructionOptimum.clauses kept
    clauses.length≤limit n es.length ∧
      (clauses.map List.length).sum≤limit n es.length*s ∧ ClauseCosts.width clauses≤s := by
  let f := DeletionObstructionOptimum.clauses kept
  let s := slots n es.length kind
  have cert := (rows_certificate kind es resolved).1
  have count : kept.length≤limit n es.length := by
    cases h : rawRows kind es with
    | none => simp [cycleRows,h] at resolved
    | some raw =>
      have same : minimal raw=kept := by simpa [cycleRows,h] using resolved
      have sub : kept⊆raw := same ▸ (minimal_spec raw).1
      obtain ⟨ticks,bound,process⟩ :=
        (NPFormal.DeletionBoundedSearch.scan_spec (expand (adjacency kind es) kind)).mp h
      exact Nat.le_trans (cert.distinct.length_le_of_subset sub)
        (Nat.le_trans (NPFormal.DeletionBoundedSearch.hit_count_bound process) bound)
  have fCount : f.length≤limit n es.length := by simpa [f,DeletionObstructionOptimum.clauses,
    DeletionBlockerOptimum.clauses,GadgetSubstitution.substitute] using count
  have sizes : ∀ row∈f,row.length≤s := by
    intro row member
    unfold f DeletionObstructionOptimum.clauses DeletionBlockerOptimum.clauses GadgetSubstitution.substitute at member
    obtain ⟨before,inBefore,rfl⟩ := List.mem_map.mp member
    obtain ⟨r,inside,rfl⟩ := List.mem_map.mp inBefore
    simp only [List.length_map]
    have unique := cert.simple r inside
    have sup : r⊆List.finRange s := fun i _ => List.mem_finRange i
    simpa only [List.length_finRange] using unique.length_le_of_subset sup
  have occurrences : s*f.length ≤ limit n es.length*s := by
    rw [Nat.mul_comm s f.length]
    exact Nat.mul_le_mul_right s fCount
  exact ⟨fCount,Nat.le_trans (ClauseCosts.occurrence_upper f s sizes) occurrences,
    (ClauseCosts.width_le f s).mpr sizes⟩

def HitsCycles {n : Nat} (kind : Kind) (es : Edges n) (w : Fin (slots n es.length kind) → Bool) : Prop :=
  ∀ row,Eligible (adjacency kind es) kind row → ∃ i∈row,w i=true

theorem preserves_hits {n : Nat} (kind : Kind) (es : Edges n) {kept : Rows (slots n es.length kind)}
    (resolved : cycleRows kind es=some kept) (w : Fin (slots n es.length kind) → Bool) :
    DeletionObstructionOptimum.hits kept w ↔ HitsCycles kind es w := by
  have certificate := rows_certificate kind es resolved
  constructor
  · intro good r eligible
    obtain ⟨q,mem,sub⟩ := certificate.2.2 r eligible
    obtain ⟨i,inside,deleted⟩ := good q mem
    exact ⟨i,sub inside,deleted⟩
  · intro good r mem
    exact good r (certificate.2.1 r mem)

theorem clauses_correct {n : Nat} (kind : Kind) (es : Edges n) {kept : Rows (slots n es.length kind)}
    (resolved : cycleRows kind es=some kept) (w : Fin (slots n es.length kind) → Bool) :
    GadgetSubstitution.evaluate .cnf (DeletionObstructionOptimum.clauses kept) w=true ↔ HitsCycles kind es w :=
  (DeletionObstructionOptimum.truth _ _).trans (preserves_hits kind es resolved w)

theorem size_minimum {n : Nat} (kind : Kind) (es : Edges n) {kept : Rows (slots n es.length kind)}
    (resolved : cycleRows kind es=some kept) (candidate : GadgetSubstitution.Formula (Fin (slots n es.length kind)))
    (law : ∀ w,GadgetSubstitution.evaluate .cnf candidate w=true ↔ HitsCycles kind es w) :
    (DeletionObstructionOptimum.clauses kept).length≤candidate.length ∧
    ((DeletionObstructionOptimum.clauses kept).map List.length).sum≤(candidate.map List.length).sum ∧
    ClauseCosts.width (DeletionObstructionOptimum.clauses kept)≤ClauseCosts.width candidate :=
  DeletionObstructionOptimum.minimum (rows_certificate kind es resolved).1 candidate
    (fun w => (law w).trans (preserves_hits kind es resolved w).symm)

end NPFormal.DeletionCycleCNF
