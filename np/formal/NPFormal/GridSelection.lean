import NPFormal.Composition
import Init.Data.List.Nat.Pairwise
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GridSelection

private def firstAccepted {n : Nat} (p : Fin n → Bool) (input : List (Fin n))
    (possible : ∃ i∈input,p i=true) : {i // input.find? p=some i} := by
  cases found : input.find? p with
  | none =>
    exfalso
    obtain ⟨i,member,accepted⟩ := possible
    have absent := List.find?_eq_none.mp found i member
    exact absent accepted
  | some i => exact ⟨i,rfl⟩

private theorem first_le {n : Nat} (p : Fin n → Bool) (input : List (Fin n))
    (ordered : input.Pairwise (fun a b => a≤b)) (i : Fin n)
    (found : input.find? p=some i) (j : Fin n) (member : j∈input) (accepted : p j=true) :
    i≤j := by
  induction input with
  | nil => simp at member
  | cons head rest ih =>
    have good := List.pairwise_cons.mp ordered
    by_cases hit : p head=true
    · have first : head=i := by
        have split := List.find?_cons_eq_some.mp found
        rcases split with direct|later
        · exact direct.2
        · simp [hit] at later
      subst i
      rcases List.mem_cons.mp member with rfl|tail
      · exact Nat.le_refl _
      · exact good.1 j tail
    · have tail : rest.find? p=some i := by
        rcases List.find?_cons_eq_some.mp found with impossible|later
        · exact False.elim (hit impossible.1)
        · exact later.2
      rcases List.mem_cons.mp member with rfl|memTail
      · exact False.elim (hit accepted)
      · exact ih good.2 tail memTail

def earliest {n : Nat} (p : Fin n → Bool) (existsTrue : ∃ j,p j=true) :
    {i : Fin n // p i=true ∧ ∀ j,p j=true → i≤j} := by
  let select := firstAccepted p (List.finRange n) (by
    obtain ⟨i,good⟩ := existsTrue
    exact ⟨i,List.mem_finRange _,good⟩)
  exact ⟨select.val,List.find?_some select.property,fun j good => first_le p (List.finRange n)
    (List.pairwise_le_finRange n) select.val select.property j (List.mem_finRange _) good⟩

def Active {r s : Nat} (p : Fin (r*s) → Bool) (positive : 0<s) (cell : Fin r × Fin s) : Prop :=
  p ((WitnessEquiv.finProduct r s positive).encode cell)=true

def cellCode {r s : Nat} (cell : Fin r × Fin s) : Nat := cell.1.val*s+cell.2.val

theorem code_compare {r s : Nat} (a b : Fin r × Fin s) :
    cellCode a≤cellCode b ↔ a.1≤b.1 ∧ (a.1=b.1 → a.2≤b.2) := by
  have low (x y : Fin r × Fin s) (order : x.1.val<y.1.val) : cellCode x<cellCode y := by
    have head := Nat.mul_le_mul_right s (show x.1.val+1≤y.1.val by omega)
    have tailBound := x.2.isLt
    simp only [cellCode,Nat.add_mul,Nat.one_mul] at head ⊢
    omega
  change cellCode a≤cellCode b ↔ a.1.val≤b.1.val ∧ (a.1=b.1 → a.2.val≤b.2.val)
  constructor
  · intro h
    have row : a.1.val≤b.1.val := by
      by_cases order : b.1.val<a.1.val
      · have opposite := low b a order
        omega
      · omega
    refine ⟨row,?_⟩
    intro same
    have equal := congrArg (fun i : Fin r => i.val*s) same
    unfold cellCode at h
    omega
  · rintro ⟨row,col⟩
    by_cases lower : a.1.val<b.1.val
    · exact Nat.le_of_lt (low a b lower)
    · have same : a.1=b.1 := Fin.ext (by omega)
      have equal := congrArg (fun i : Fin r => i.val*s) same
      have colBound := col same
      unfold cellCode
      omega

def EarliestCell {r s : Nat} (p : Fin (r*s) → Bool) (positive : 0<s) :=
  {cell : Fin r × Fin s // Active p positive cell ∧
    (∀ other,Active p positive other → cell.1≤other.1) ∧
    (∀ other,Active p positive other → cell.1=other.1 → cell.2≤other.2)}

/-- Rows preceding an active row and columns preceding an active column are
    exactly the row-major comparisons used by the grid's two prefix checks. -/
def firstCell {r s : Nat} (p : Fin (r*s) → Bool) (positive : 0<s) (witness : ∃ i,p i=true) :
    EarliestCell p positive := by
  let packing := WitnessEquiv.finProduct r s positive
  let first := earliest p witness
  let cell := packing.decode first.val
  have equal : packing.encode cell=first.val := packing.encode_decode first.val
  have accepted : Active p positive cell := by
    change p (packing.encode cell)=true
    rw [equal]
    exact first.property.1
  have bounds (other : Fin r × Fin s) (hot : Active p positive other) :
      cell.1≤other.1 ∧ (cell.1=other.1 → cell.2≤other.2) := by
    apply (code_compare cell other).mp
    have earliest := first.property.2 (packing.encode other) hot
    have compare : packing.encode cell≤packing.encode other := by
      rw [equal]
      exact earliest
    exact compare
  exact ⟨cell,accepted,fun other h => (bounds other h).1,fun other h => (bounds other h).2⟩

theorem unique {r s : Nat} (p : Fin (r*s) → Bool) (positive : 0<s) (a b : EarliestCell p positive) :
    a=b := by
  let packing := WitnessEquiv.finProduct r s positive
  have le : packing.encode a.val≤packing.encode b.val :=
    (code_compare a.val b.val).mpr ⟨a.property.2.1 b.val b.property.1,a.property.2.2 b.val b.property.1⟩
  have ge : packing.encode b.val≤packing.encode a.val :=
    (code_compare b.val a.val).mpr ⟨b.property.2.1 a.val a.property.1,b.property.2.2 a.val a.property.1⟩
  apply Subtype.ext
  exact packing.encode_injective (Fin.ext (Nat.le_antisymm le ge))

end NPFormal.GridSelection
