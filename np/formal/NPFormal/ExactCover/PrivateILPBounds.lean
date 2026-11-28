import NPFormal.BinaryILP
import NPFormal.FiniteRegions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.PrivateILPBounds
open BinaryILP
open FiniteRegions

def coversUnits {s : Nat} (rows : List (Row s)) : Prop :=
  ∀ r∈rows,∀ i,r.coefficient i≤r.rhs

def rejectsZero {s : Nat} (rows : List (Row s)) : Prop := ∃ r∈rows,r.rhs<0

def rejectsPairs {s : Nat} (rows : List (Row s)) : Prop :=
  ∀ i j : Fin s,i≠j → ∃ r∈rows,r.rhs<r.coefficient i+r.coefficient j

theorem negative {s : Nat} (rows : List (Row s)) (units : coversUnits rows) (zero : rejectsZero rows) :
    ∃ r∈rows,r.rhs<0 ∧ ∀ i,r.coefficient i<0 := by
  obtain ⟨r,inRows,bound⟩ := zero
  exact ⟨r,inRows,bound,fun i => Int.lt_of_le_of_lt (units r inRows i) bound⟩

theorem positive {s : Nat} (rows : List (Row s)) (units : coversUnits rows) (pairs : rejectsPairs rows)
    (i j : Fin s) (different : i≠j) : ∃ r∈rows,0<r.rhs ∧ 0<r.coefficient i ∧ 0<r.coefficient j := by
  obtain ⟨r,inRows,bound⟩ := pairs i j different
  have left := units r inRows i
  have right := units r inRows j
  exact ⟨r,inRows,by omega,by omega,by omega⟩

theorem two_rows {s : Nat} (rows : List (Row s)) (units : coversUnits rows) (zero : rejectsZero rows)
    (pairs : rejectsPairs rows) (i j : Fin s) (different : i≠j) : 2≤rows.length := by
  obtain ⟨lo,inLow,negativeBound,_⟩ := negative rows units zero
  obtain ⟨hi,inHigh,positiveBound,_,_⟩ := positive rows units pairs i j different
  have apart : lo≠hi := by intro same; subst hi; omega
  cases rows with
  | nil => contradiction
  | cons r rest =>
    cases rest with
    | nil =>
      have first := List.mem_singleton.mp inLow
      have second := List.mem_singleton.mp inHigh
      exact (apart (first.trans second.symm)).elim
    | cons q rest => simp

theorem other_index {s : Nat} (many : 2≤s) (i : Fin s) : ∃ j : Fin s,i≠j := by
  let a : Fin s := ⟨0,by omega⟩
  let b : Fin s := ⟨1,by omega⟩
  by_cases eq : i=a
  · refine ⟨b,fun same => ?_⟩
    have impossible : (0 : Nat)=1 := congrArg Fin.val (eq.symm.trans same)
    contradiction
  · exact ⟨a,eq⟩

theorem nonzeros_by_column {s : Nat} (rows : List (Row s)) :
    nonzeros (pack s rows)=mass (List.finRange s) (fun i => card rows (fun r => decide (r.coefficient i≠0))) := by
  change (mass rows (fun r => card (List.finRange s) (fun i => decide (r.coefficient i≠0))))=_
  simp only [card_mass]
  exact mass_swap _ _ _

theorem nonzeros_minimum {s : Nat} (rows : List (Row s)) (units : coversUnits rows) (zero : rejectsZero rows)
    (pairs : rejectsPairs rows) (many : 2≤s) : 2*s≤nonzeros (pack s rows) := by
  obtain ⟨lo,inLow,loBound,negativeAll⟩ := negative rows units zero
  rw [nonzeros_by_column]
  have base : mass (List.finRange s) (fun _ => 2)=2*s := by rw [mass_const,List.length_finRange]
  rw [← base]
  apply mass_le
  intro i _
  obtain ⟨j,other⟩ := other_index many i
  obtain ⟨hi,inHigh,hiBound,positiveI,_⟩ := positive rows units pairs i j other
  have apart : lo≠hi := by intro same; subst hi; omega
  have noDup : ([lo,hi] : List (Row s)).Nodup := by simp [apart]
  exact noDup.length_le_of_subset (l₂:=rows.filter (fun r => decide (r.coefficient i≠0))) (by
    intro r present
    rcases List.mem_cons.mp present with rfl | last
    · exact List.mem_filter.mpr ⟨inLow,decide_eq_true (Int.ne_of_lt (negativeAll i))⟩
    · obtain rfl := List.mem_singleton.mp last
      exact List.mem_filter.mpr ⟨inHigh,decide_eq_true (fun eq => by omega)⟩)

theorem positive_width (z : Int) (bits : Nat) (positive : 0<z) (fit : SignedWidths.fits z bits) : 2≤bits := by
  by_cases large : 2≤bits
  · exact large
  · have bound : bits-1=0 := by omega
    have upper := fit.2
    change z < Int.ofNat (2^(bits-1)) at upper
    rw [bound] at upper
    change z<1 at upper
    omega

theorem fields_minimum {s : Nat} (rows : List (Row s)) (units : coversUnits rows)
    (pairs : rejectsPairs rows) (many : 2≤s) : 2≤(pack s rows).coefficientBits ∧ 2≤(pack s rows).rhsBits := by
  let i : Fin s := ⟨0,by omega⟩
  obtain ⟨j,different⟩ := other_index many i
  obtain ⟨hi,inHigh,hiBound,positiveI,_⟩ := positive rows units pairs i j different
  exact ⟨positive_width _ _ positiveI ((pack s rows).coefficientsFit hi inHigh i),
    positive_width _ _ hiBound ((pack s rows).rhsFit hi inHigh)⟩

end NPFormal.PrivateILPBounds
