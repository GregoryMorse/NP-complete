import NPFormal.BinaryILP
import NPFormal.CSP.OneHotTables
import NPFormal.FiniteRegions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.IndexedExactCover

structure Instance where
  elements : Nat
  rows : Nat
  has : Fin rows → Fin elements → Bool

def column (p : Instance) (w : Fin p.rows → Bool) (e : Fin p.elements) (r : Fin p.rows) : Bool :=
  p.has r e && w r

def hits (p : Instance) (w : Fin p.rows → Bool) (e : Fin p.elements) : Nat :=
  ((List.finRange p.rows).filter (column p w e)).length

def valid (p : Instance) (w : Fin p.rows → Bool) : Prop := ∀ e,hits p w e=1

def problem : Problem where
  Instance := Instance
  Witness p := Fin p.rows → Bool
  valid := valid

theorem exact_column {n : Nat} (bits : Fin n → Bool) :
    ((List.finRange n).filter bits).length=1 ↔ PermutationMatrix.ExactlyOne bits := by
  constructor
  · intro size
    let chosen := (List.finRange n).filter bits
    have shape : ∃ u,chosen=[u] := by
      cases split : chosen with
      | nil =>
        change chosen.length=1 at size
        rw [split] at size
        contradiction
      | cons u rest =>
        change chosen.length=1 at size
        rw [split,List.length_cons] at size
        have empty : rest=[] := List.length_eq_zero_iff.mp (by omega)
        exact ⟨u,by rw [empty]⟩
    obtain ⟨u,shape⟩ := shape
    have selected (r : Fin n) : bits r=true ↔ r=u := by
      have member : r∈chosen ↔ bits r=true := by simp [chosen]
      rw [shape,List.mem_singleton] at member
      exact member.symm
    exact ⟨⟨u,(selected u).mpr rfl⟩,fun a b left right => ((selected a).mp left).trans ((selected b).mp right).symm⟩
  · intro one
    let u := OneHotTables.selected bits one
    let chosen := (List.finRange n).filter bits
    have found (r : Fin n) : r∈chosen ↔ r∈[u] := by
      simpa only [chosen,List.mem_filter,List.mem_finRange,true_and,List.mem_singleton] using
        OneHotTables.bit_iff bits one r
    have noDup : chosen.Nodup := (List.nodup_finRange n).filter _
    have atMost := noDup.length_le_of_subset (l₂:=[u]) (fun r h => (found r).mp h)
    have atLeast := (by simp : [u].Nodup).length_le_of_subset (l₂:=chosen) (fun r h => (found r).mpr h)
    exact Nat.le_antisymm atMost atLeast

def signedRow (p : Instance) (e : Fin p.elements) (a : Int) : BinaryILP.Row p.rows :=
  ⟨fun v => a*IntegerSums.bit (p.has v e),a⟩

def inequalities (p : Instance) : List (BinaryILP.Row p.rows) :=
  (List.finRange p.elements).flatMap (fun e => [signedRow p e 1,signedRow p e (-1)])

def ilp (p : Instance) : BinaryILP.Instance := BinaryILP.pack p.rows (inequalities p)

theorem local_sum (p : Instance) (w : Fin p.rows → Bool) (e : Fin p.elements) :
    IntegerSums.dot (List.finRange p.rows) (fun r => IntegerSums.bit (p.has r e)) w=hits p w e := by
  unfold IntegerSums.dot hits
  rw [← IntegerSums.bit_count]
  apply IntegerSums.total_congr
  intro i _
  cases member : p.has i e <;> cases selected : w i <;> simp [IntegerSums.bit,column,member,selected]

theorem signed_sum (p : Instance) (w : Fin p.rows → Bool) (e : Fin p.elements) (a : Int) :
    (signedRow p e a).lhs w=a*(hits p w e : Int) := by
  unfold signedRow BinaryILP.Row.lhs IntegerSums.dot
  simp only [Int.mul_assoc,IntegerSums.total_scale]
  exact congrArg (fun z => a*z) (local_sum p w e)

theorem semantics (p : Instance) (w : Fin p.rows → Bool) : valid p w ↔ BinaryILP.accepts (ilp p) w := by
  apply Iff.trans ?_ (BinaryILP.accepts_iff (ilp p) w).symm
  change valid p w ↔ ∀ r∈inequalities p,r.lhs w≤r.rhs
  constructor
  · intro accepted r present
    obtain ⟨e,_,inside⟩ := List.mem_flatMap.mp present
    have count := accepted e
    rcases List.mem_cons.mp inside with direct | last
    · subst r
      rw [signed_sum,count]
      exact Int.le_refl 1
    · have single := List.mem_singleton.mp last
      subst r
      rw [signed_sum,count]
      exact Int.le_refl (-1)
  · intro accepted e
    have upper := accepted (signedRow p e 1) (List.mem_flatMap.mpr ⟨e,List.mem_finRange e,by simp⟩)
    have lower := accepted (signedRow p e (-1)) (List.mem_flatMap.mpr ⟨e,List.mem_finRange e,by simp⟩)
    rw [signed_sum] at upper lower
    change (1 : Int)*(hits p w e : Int)≤1 at upper
    change (-1 : Int)*(hits p w e : Int)≤-1 at lower
    omega

def toILP : ParsimoniousReduction problem BinaryILP.problem where
  map := ilp
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p)

theorem row_count (p : Instance) : (ilp p).rows.length=2*p.elements := by
  simp [ilp,BinaryILP.pack,inequalities,List.length_flatMap,List.map_const',List.sum_replicate_nat,Nat.mul_comm]

def incidences (p : Instance) : Nat :=
  ((List.finRange p.elements).map (fun e => ((List.finRange p.rows).filter (fun v => p.has v e)).length)).sum

theorem row_nonzeros (p : Instance) (e : Fin p.elements) (a : Int) (nonzero : a≠0) :
    BinaryILP.rowNonzeros (signedRow p e a)=((List.finRange p.rows).filter (fun v => p.has v e)).length := by
  unfold BinaryILP.rowNonzeros
  congr 1
  apply List.filter_congr
  intro v _
  cases present : p.has v e <;> simp [signedRow,IntegerSums.bit,present,nonzero]

theorem nonzero_total (p : Instance) : BinaryILP.nonzeros (ilp p)=2*incidences p := by
  let count := fun e => ((List.finRange p.rows).filter (fun v => p.has v e)).length
  have collect (es : List (Fin p.elements)) :
      ((es.flatMap (fun e => [signedRow p e 1,signedRow p e (-1)])).map BinaryILP.rowNonzeros).sum =
        2*(es.map count).sum := by
    induction es with
    | nil => rfl
    | cons e rest ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons,List.sum_cons,ih,Nat.mul_add]
      rw [row_nonzeros p e 1 (by decide),row_nonzeros p e (-1) (by decide)]
      change count e+(count e+2*(rest.map count).sum)=2*count e+2*(rest.map count).sum
      omega
  exact collect (List.finRange p.elements)

theorem signed_unit_field (xs : List Int) (small : ∀ z∈xs,z=0 ∨ z=1 ∨ z=(-1)) :
    SignedWidths.fieldWidth xs=if (1 : Int)∈xs then 2 else 1 := by
  by_cases positive : (1 : Int)∈xs
  · rw [ite_eq_left positive]
    apply Nat.le_antisymm
    · apply SignedWidths.field_minimum xs 2 (by decide)
      intro z present
      rcases small z present with rfl | rfl | rfl <;> decide
    · have unit : SignedWidths.width 1=2 := by simp [SignedWidths.width,SignedWidths.magnitude,BinaryWidths.one]
      rw [← unit]
      exact SignedWidths.minimum 1 _ (SignedWidths.field_positive xs) (SignedWidths.field_fits xs 1 positive)
  · rw [ite_eq_right positive]
    apply Nat.le_antisymm
    · apply SignedWidths.field_minimum xs 1 (by decide)
      intro z present
      rcases small z present with rfl | rfl | rfl
      · decide
      · exact (positive present).elim
      · decide
    · exact SignedWidths.field_positive xs

theorem coefficients_small (p : Instance) (z : Int) (seen : z∈BinaryILP.coefficientData p.rows (inequalities p)) :
    z=0 ∨ z=1 ∨ z=(-1) := by
  obtain ⟨r,member,v,rfl⟩ := (BinaryILP.coefficient_member (inequalities p) z).mp seen
  obtain ⟨e,_,present⟩ := List.mem_flatMap.mp member
  rcases List.mem_cons.mp present with rfl | last
  · cases h : p.has v e <;> simp [signedRow,IntegerSums.bit,h]
  · obtain rfl := List.mem_singleton.mp last
    cases h : p.has v e <;> simp [signedRow,IntegerSums.bit,h]

theorem coefficients_contain_one (p : Instance) :
    (1 : Int)∈BinaryILP.coefficientData p.rows (inequalities p) ↔ ∃ e v,p.has v e=true := by
  rw [BinaryILP.coefficient_member]
  constructor
  · rintro ⟨r,found,v,value⟩
    obtain ⟨e,_,present⟩ := List.mem_flatMap.mp found
    rcases List.mem_cons.mp present with rfl | last
    · exact ⟨e,v,by simpa [signedRow,IntegerSums.bit] using value⟩
    · obtain rfl := List.mem_singleton.mp last
      cases h : p.has v e <;> simp [signedRow,IntegerSums.bit,h] at value
  · rintro ⟨e,v,present⟩
    exact ⟨signedRow p e 1,List.mem_flatMap.mpr ⟨e,List.mem_finRange e,by simp⟩,v,
      by simp [signedRow,IntegerSums.bit,present]⟩

theorem coefficient_width (p : Instance) :
    (ilp p).coefficientBits=if ∃ e v,p.has v e=true then 2 else 1 := by
  change SignedWidths.fieldWidth (BinaryILP.coefficientData p.rows (inequalities p))=_
  rw [signed_unit_field _ (coefficients_small p)]
  simp only [coefficients_contain_one]

theorem right_width (p : Instance) : (ilp p).rhsBits=if p.elements=0 then 1 else 2 := by
  let values := BinaryILP.rhsData (inequalities p)
  have small : ∀ z∈values,z=0 ∨ z=1 ∨ z=(-1) := by
    intro z seen
    obtain ⟨r,member,rfl⟩ := (BinaryILP.rhs_member (inequalities p) z).mp seen
    obtain ⟨e,_,present⟩ := List.mem_flatMap.mp member
    rcases List.mem_cons.mp present with rfl | last
    · exact Or.inr (Or.inl rfl)
    · obtain rfl := List.mem_singleton.mp last
      exact Or.inr (Or.inr rfl)
  change SignedWidths.fieldWidth values=_
  rw [signed_unit_field _ small]
  cases h : p.elements with
  | zero =>
    have no : inequalities p=[] := List.length_eq_zero_iff.mp (by
      change (ilp p).rows.length=0
      rw [row_count,h])
    simp [values,BinaryILP.rhsData,no]
  | succ n =>
    let e : Fin p.elements := ⟨0,by omega⟩
    have positive : (1 : Int)∈values := (BinaryILP.rhs_member (inequalities p) 1).mpr
      ⟨signedRow p e 1,List.mem_flatMap.mpr ⟨e,List.mem_finRange e,by simp⟩,rfl⟩
    simp [positive]

theorem emitted (p : Instance) :
    let b := if ∃ e v,p.has v e=true then 2 else 1
    let r := if p.elements=0 then 1 else 2
    let q := ilp p
    q.n=p.rows ∧ q.rows.length=2*p.elements ∧ BinaryILP.nonzeros q=2*incidences p ∧
      q.coefficientBits=b ∧ q.rhsBits=r ∧
      BinaryILP.payload q=p.rows*(2*p.elements)*b+2*p.elements*r := by
  exact ⟨rfl,row_count p,nonzero_total p,coefficient_width p,right_width p,by
    rw [BinaryILP.payload,row_count,coefficient_width,right_width] <;> rfl⟩

end NPFormal.IndexedExactCover
