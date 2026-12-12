import SelectorIncidence
import GuardedRowIncidence

namespace NPFormal.SelectorShapes

open SelectorLabels SelectorGraph SelectorIncidence GuardedRowIncidence

abbrev rowLabel {p k : Nat} (i : Fin p) (s : Fin 8) : Fin (11*p+1+k) :=
  label (.row i s)

abbrev portLabel {p k : Nat} (i : Fin p) (isExit : Bool) : Fin (11*p+1+k) :=
  label (.port i isExit)

theorem row_inputs {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) (s : Fin 8) (u : Fin (11*p+1+k)) :
    adjacent pairs outside u (rowLabel i s) = true ↔
      u ∈ (rowNeighborhoods i s).1.map label := by
  rw [incoming_labels pairs outside i u (.row i s) rfl]
  rw [← row_local_neighbors pairs i s]

theorem row_outputs {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) (s : Fin 8) (v : Fin (11*p+1+k)) :
    adjacent pairs outside (rowLabel i s) v = true ↔
      v ∈ (rowNeighborhoods i s).2.map label := by
  rw [outgoing_labels pairs outside i (.row i s) v rfl]
  rw [← row_local_neighbors pairs i s]

theorem rowLabel_ne {p k : Nat} (i : Fin p) {s t : Fin 8} (different : s ≠ t) :
    rowLabel (k:=k) i s ≠ rowLabel i t :=
  fun eq => different ((Vertex.row.inj (label_injective eq)).2)

theorem port_row_ne {p k : Nat} (i : Fin p) (isExit : Bool) (s : Fin 8) :
    portLabel (k:=k) i isExit ≠ rowLabel i s :=
  fun eq => nomatch (label_injective eq)

theorem entry_occurrence {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) :
    OccurrenceShape (adjacent pairs outside) (rowLabel i 2) (rowLabel i 1)
      (rowLabel i 3) (rowLabel i 0) (portLabel i false) := by
  refine ⟨port_row_ne i false 3, port_row_ne i false 0, port_row_ne i false 2, port_row_ne i false 1,
    rowLabel_ne i (by decide), rowLabel_ne i (by decide), ?_, ?_, ?_, ?_⟩
  · intro u arc
    have mem := (row_inputs pairs outside i 2 u).mp arc
    change u ∈ [rowLabel i 1, rowLabel i 3] at mem
    simpa [or_comm] using mem
  · intro v arc
    have mem := (row_outputs pairs outside i 2 v).mp arc
    change v ∈ [rowLabel i 3, portLabel i false] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.imp id Or.inr
  · intro u arc
    have mem := (row_inputs pairs outside i 1 u).mp arc
    change u ∈ [rowLabel i 0, portLabel i false] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.imp id Or.inr
  · intro v arc
    have mem := (row_outputs pairs outside i 1 v).mp arc
    change v ∈ [rowLabel i 0, rowLabel i 2] at mem
    simpa using mem

theorem exit_occurrence {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) :
    OccurrenceShape (adjacent pairs outside) (rowLabel i 5) (rowLabel i 4)
      (rowLabel i 6) (rowLabel i 3) (portLabel i true) := by
  refine ⟨port_row_ne i true 6, port_row_ne i true 3, port_row_ne i true 5, port_row_ne i true 4,
    rowLabel_ne i (by decide), rowLabel_ne i (by decide), ?_, ?_, ?_, ?_⟩
  · intro u arc
    have mem := (row_inputs pairs outside i 5 u).mp arc
    change u ∈ [rowLabel i 4, rowLabel i 6] at mem
    simpa [or_comm] using mem
  · intro v arc
    have mem := (row_outputs pairs outside i 5 v).mp arc
    change v ∈ [rowLabel i 6, portLabel i true] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.imp id Or.inr
  · intro u arc
    have mem := (row_inputs pairs outside i 4 u).mp arc
    change u ∈ [rowLabel i 3, portLabel i true] at mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    exact mem.imp id Or.inr
  · intro v arc
    have mem := (row_outputs pairs outside i 4 v).mp arc
    change v ∈ [rowLabel i 3, rowLabel i 5] at mem
    simpa using mem

theorem entry_mandatory {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) :
    adjacent pairs outside (rowLabel i 2) (rowLabel i 1) = false := by
  apply Bool.eq_false_iff.mpr
  intro used
  have mem := (row_outputs pairs outside i 2 (rowLabel i 1)).mp used
  change rowLabel i 1 ∈ [rowLabel i 3,portLabel i false] at mem
  simp [rowLabel_ne (k:=k) i (s:=1) (t:=3) (by decide), (port_row_ne (k:=k) i false 1).symm] at mem

theorem exit_mandatory {p k : Nat} (pairs : Fin p → Fin k × Fin k)
    (outside : List (Fin k × Fin k)) (i : Fin p) :
    adjacent pairs outside (rowLabel i 5) (rowLabel i 4) = false := by
  apply Bool.eq_false_iff.mpr
  intro used
  have mem := (row_outputs pairs outside i 5 (rowLabel i 4)).mp used
  change rowLabel i 4 ∈ [rowLabel i 6,portLabel i true] at mem
  simp [rowLabel_ne (k:=k) i (s:=4) (t:=6) (by decide), (port_row_ne (k:=k) i true 4).symm] at mem

end NPFormal.SelectorShapes
