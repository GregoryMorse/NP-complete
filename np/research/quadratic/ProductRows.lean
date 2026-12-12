import NPFormal.BinaryILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.ProductRows
open IntegerSums SignedWidths

structure Row where
  first : Int
  second : Int
  output : Int
  bound : Int
  deriving DecidableEq

def lhs (r : Row) (x y z : Bool) : Int :=
  r.first * bit x + r.second * bit y + r.output * bit z

def holds (rs : List Row) (x y z : Bool) : Prop :=
  ∀ r ∈ rs, lhs r x y z ≤ r.bound

def Represents (rs : List Row) : Prop :=
  ∀ x y z, holds rs x y z ↔ z = (x && y)

def unit : List Row := [⟨-1,0,1,0⟩,⟨0,-1,1,0⟩,⟨1,1,-1,1⟩]
def compact : List Row := [⟨-1,-1,2,0⟩,⟨1,1,-1,1⟩]

def rows (two : Bool) : List Row := if two then compact else unit

theorem correct (two : Bool) : Represents (rows two) := by
  intro x y z
  cases two <;> cases x <;> cases y <;> cases z <;>
    simp [rows,holds,unit,compact,lhs,bit]

def nonzeros (r : Row) : Nat :=
  (if r.first=0 then 0 else 1)+(if r.second=0 then 0 else 1)+(if r.output=0 then 0 else 1)

def cost (rs : List Row) : Nat := (rs.map nonzeros).sum

def CoefficientsFit (rs : List Row) (w : Nat) : Prop :=
  ∀ r ∈ rs, fits r.first w ∧ fits r.second w ∧ fits r.output w

def BoundsFit (rs : List Row) (w : Nat) : Prop := ∀ r ∈ rs, fits r.bound w

theorem unit_metrics : unit.length=3 ∧ cost unit=7 ∧ CoefficientsFit unit 2 ∧ BoundsFit unit 2 := by
  simp [unit,cost,nonzeros,CoefficientsFit,BoundsFit]
  decide

theorem compact_metrics :
    compact.length=2 ∧ cost compact=6 ∧ CoefficientsFit compact 3 ∧ BoundsFit compact 2 := by
  simp [compact,cost,nonzeros,CoefficientsFit,BoundsFit]
  decide

private theorem rejected {rs : List Row} {x y z : Bool} (bad : ¬holds rs x y z) :
    ∃ r ∈ rs, r.bound < lhs r x y z := by
  apply Classical.byContradiction
  intro absent
  exact bad (fun r member => Int.le_of_not_gt (fun less => absent ⟨r,member,less⟩))

private theorem reject110 {rs : List Row} (rep : Represents rs) :
    ∃ r ∈ rs, 0<r.first ∧ 0<r.second ∧ r.output<0 ∧ 0<r.bound := by
  obtain ⟨r,member,above⟩ := rejected (rs:=rs) (x:=true) (y:=true) (z:=false)
    (fun h => by have invalid := (rep _ _ _).mp h; contradiction)
  have a := (rep true false false).mpr rfl r member
  have b := (rep false true false).mpr rfl r member
  have c := (rep true true true).mpr rfl r member
  simp [lhs,bit] at a b c above
  exact ⟨r,member,by omega,by omega,by omega,by omega⟩

private theorem reject011 {rs : List Row} (rep : Represents rs) :
    ∃ r ∈ rs, r.first<0 ∧ 0<r.output ∧ r.bound<r.second+r.output := by
  obtain ⟨r,member,above⟩ := rejected (rs:=rs) (x:=false) (y:=true) (z:=true)
    (fun h => by have invalid := (rep _ _ _).mp h; contradiction)
  have a := (rep false true false).mpr rfl r member
  have c := (rep true true true).mpr rfl r member
  simp [lhs,bit] at a c above
  exact ⟨r,member,by omega,by omega,above⟩

private theorem reject101 {rs : List Row} (rep : Represents rs) :
    ∃ r ∈ rs, r.second<0 ∧ 0<r.output ∧ r.bound<r.first+r.output := by
  obtain ⟨r,member,above⟩ := rejected (rs:=rs) (x:=true) (y:=false) (z:=true)
    (fun h => by have invalid := (rep _ _ _).mp h; contradiction)
  have a := (rep true false false).mpr rfl r member
  have c := (rep true true true).mpr rfl r member
  simp [lhs,bit] at a c above
  exact ⟨r,member,by omega,by omega,above⟩

private theorem remove_one (rs : List Row) (r : Row) (seen : r ∈ rs) :
    ∃ tail : List Row, rs.length=tail.length+1 ∧ cost rs=cost tail+nonzeros r ∧
      ∀ s ∈ rs, s≠r → s∈tail := by
  induction rs with
  | nil => simp at seen
  | cons head rest ih =>
    rcases List.mem_cons.mp seen with h | h
    · subst head
      refine ⟨rest,rfl,?_,?_⟩
      · simp [cost,Nat.add_comm]
      · intro s inside different
        exact (List.mem_cons.mp inside).resolve_left different
    · obtain ⟨tail,len,weight,remaining⟩ := ih h
      refine ⟨head::tail,?_,?_,?_⟩
      · simp [len]
      · change nonzeros head+cost rest=nonzeros head+cost tail+nonzeros r
        rw [weight,Nat.add_assoc]
      · intro s inside different
        rcases List.mem_cons.mp inside with h | h
        · exact List.mem_cons.mpr (.inl h)
        · exact List.mem_cons.mpr (.inr (remaining s h different))

private theorem one_cost (rs : List Row) (r : Row) (seen : r ∈ rs) :
    1 ≤ rs.length ∧ nonzeros r ≤ cost rs := by
  obtain ⟨_,len,weight,_⟩ := remove_one rs r seen
  omega

private theorem width_two {z : Int} {w : Nat} (positive : 0<z) (f : fits z w) :
    2≤w := by
  apply Nat.le_of_not_gt
  intro small
  have d : w-1=0 := by omega
  have h := f.2
  change z < Int.ofNat (2^(w-1)) at h
  rw [d] at h
  change z < 1 at h
  omega

private theorem width_three {z : Int} {w : Nat} (large : 2≤z) (f : fits z w) :
    3≤w := by
  have two := width_two (show 0<z by omega) f
  apply Nat.le_of_not_gt
  intro small
  have d : w=2 := by omega
  subst w
  have h : z<2 := f.2
  omega

/-- Every fixed-coordinate signed representation is dominated by the compact
    or unit-coefficient layout on rows, nonzeros and both field widths. -/
theorem frontier (rs : List Row) (a b : Nat) (rep : Represents rs)
    (coeff : CoefficientsFit rs a) (bounds : BoundsFit rs b) :
    (2≤rs.length ∧ 6≤cost rs ∧ 3≤a ∧ 2≤b) ∨
    (3≤rs.length ∧ 7≤cost rs ∧ 2≤a ∧ 2≤b) := by
  obtain ⟨top,topMem,t₁,t₂,tn,bt⟩ := reject110 rep
  obtain ⟨left,leftMem,la,lz,lbad⟩ := reject011 rep
  obtain ⟨right,rightMem,rb,rz,rbad⟩ := reject101 rep
  have lt : left ≠ top := fun h => by subst left; omega
  have rt : right ≠ top := fun h => by subst right; omega
  have tcost : nonzeros top=3 := by
    simp [nonzeros,Int.ne_of_gt t₁,Int.ne_of_gt t₂,Int.ne_of_lt tn]
  obtain ⟨rest,len,weight,remaining⟩ := remove_one rs top topMem
  have lmem := remaining left leftMem lt
  have rmem := remaining right rightMem rt
  have aw := width_two t₁ (coeff top topMem).1
  have bw := width_two bt (bounds top topMem)
  by_cases same : left=right
  · subst right
    have lcost : nonzeros left=3 := by
      simp [nonzeros,Int.ne_of_lt la,Int.ne_of_lt rb,Int.ne_of_gt lz]
    have empty := (rep false false false).mpr rfl left leftMem
    simp [lhs,bit] at empty
    have big : 2≤left.output := by omega
    obtain ⟨lc,lweight⟩ := one_cost rest left lmem
    exact Or.inl ⟨by omega,by omega,width_three big (coeff left leftMem).2.2,bw⟩
  · obtain ⟨other,len₂,weight₂,afterLeft⟩ := remove_one rest left lmem
    obtain ⟨rc,rweight⟩ := one_cost other right (afterLeft right rmem (Ne.symm same))
    have lcost : 2≤nonzeros left := by
      simp [nonzeros,Int.ne_of_lt la,Int.ne_of_gt lz]
    have rCost : 2≤nonzeros right := by
      simp [nonzeros,Int.ne_of_lt rb,Int.ne_of_gt rz]
    exact Or.inr ⟨by omega,by omega,aw,bw⟩

end NPFormal.ProductRows
