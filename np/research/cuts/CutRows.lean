import ProductRows
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CutRows
open IntegerSums SignedWidths ProductRows

def cut (x y : Bool) : Bool := x != y

def rows (exact : Bool) : List Row :=
  (if exact then [⟨1,-1,-1,0⟩,⟨-1,1,-1,0⟩] else []) ++
  [⟨-1,-1,1,0⟩,⟨1,1,1,2⟩]

def Required (exact x y z : Bool) : Prop :=
  if exact then z = cut x y else bit z ≤ bit (cut x y)

def Represents (rs : List Row) (exact : Bool) : Prop :=
  ∀ x y z, ProductRows.holds rs x y z ↔ Required exact x y z

theorem correct (exact : Bool) : Represents (rows exact) exact := by
  intro x y z
  cases exact <;> cases x <;> cases y <;> cases z <;>
    simp [rows,ProductRows.holds,lhs,bit,cut,Required]

theorem length_rows (exact : Bool) : (rows exact).length = if exact then 4 else 2 := by
  cases exact <;> rfl

theorem weights (exact : Bool) (r : Row) (mem : r∈rows exact) :
    (r.first = -1 ∨ r.first = 1) ∧ (r.second = -1 ∨ r.second = 1) ∧
    (r.output = -1 ∨ r.output = 1) ∧ (r.bound = 0 ∨ r.bound = 2) := by
  cases exact <;> simp [rows] at mem
  all_goals rcases mem with rfl | rfl | rfl | rfl <;> decide

theorem full_support (exact : Bool) (r : Row) (mem : r∈rows exact) : nonzeros r=3 := by
  obtain ⟨a,b,c,_⟩ := weights exact r mem
  rcases a with a | a <;> rcases b with b | b <;> rcases c with c | c <;>
    simp [nonzeros,a,b,c]

theorem sum_cap_member (exact : Bool) : (⟨1,1,1,2⟩ : Row) ∈ rows exact := by
  cases exact <;> simp [rows]

theorem bit_mono (exact x y z : Bool) (h : Required exact x y z) : bit z ≤ bit (cut x y) := by
  cases exact
  · exact h
  · have eq : z = cut x y := h
    rw [eq]
    exact Int.le_refl _

theorem exact_at (exact x y : Bool) : Required exact x y (cut x y) := by
  cases exact
  · exact Int.le_refl _
  · rfl

def Sound (rs : List Row) (exact : Bool) : Prop :=
  (∀ x y, ProductRows.holds rs x y (cut x y)) ∧
  (∀ x y z, ProductRows.holds rs x y z → Required exact x y z)

theorem sound (exact : Bool) : Sound (rows exact) exact :=
  ⟨fun x y => (correct exact x y _).mpr (exact_at exact x y),
   fun x y z => (correct exact x y z).mp⟩

private theorem rejected {rs : List Row} {x y z : Bool} (bad : ¬ProductRows.holds rs x y z) :
    ∃ r∈rs, r.bound < lhs r x y z := by
  apply Classical.byContradiction
  intro none
  exact bad (fun r mem => Int.le_of_not_gt (fun less => none ⟨r,mem,less⟩))

private theorem reject001 {rs : List Row} {exact : Bool} (rep : Sound rs exact) :
    ∃ r∈rs, r.first<0 ∧ r.second<0 ∧ 0<r.output := by
  obtain ⟨r,mem,bad⟩ := rejected (rs:=rs) (x:=false) (y:=false) (z:=true)
    (fun h => by have invalid := bit_mono _ _ _ _ (rep.2 _ _ _ h); simp [bit,cut] at invalid)
  have zero := rep.1 false false r mem
  have first := rep.1 true false r mem
  have second := rep.1 false true r mem
  simp [lhs,bit,cut] at zero first second bad
  exact ⟨r,mem,by omega,by omega,by omega⟩

private theorem reject010 {rs : List Row} (rep : Sound rs true) :
    ∃ r∈rs, r.first<0 ∧ 0<r.second ∧ r.output<0 := by
  obtain ⟨r,mem,bad⟩ := rejected (rs:=rs) (x:=false) (y:=true) (z:=false)
    (fun h => by have invalid := rep.2 _ _ _ h; simp [Required,cut] at invalid)
  have zero := rep.1 false false r mem
  have first := rep.1 true true r mem
  have second := rep.1 false true r mem
  simp [lhs,bit,cut] at zero first second bad
  exact ⟨r,mem,by omega,by omega,by omega⟩

private theorem reject100 {rs : List Row} (rep : Sound rs true) :
    ∃ r∈rs, 0<r.first ∧ r.second<0 ∧ r.output<0 := by
  obtain ⟨r,mem,bad⟩ := rejected (rs:=rs) (x:=true) (y:=false) (z:=false)
    (fun h => by have invalid := rep.2 _ _ _ h; simp [Required,cut] at invalid)
  have zero := rep.1 false false r mem
  have first := rep.1 true true r mem
  have second := rep.1 true false r mem
  simp [lhs,bit,cut] at zero first second bad
  exact ⟨r,mem,by omega,by omega,by omega⟩

private theorem reject111 {rs : List Row} {exact : Bool} (rep : Sound rs exact) :
    ∃ r∈rs, 0<r.first ∧ 0<r.second ∧ 0<r.output ∧ 2≤r.bound := by
  obtain ⟨r,mem,bad⟩ := rejected (rs:=rs) (x:=true) (y:=true) (z:=true)
    (fun h => by have invalid := bit_mono _ _ _ _ (rep.2 _ _ _ h); simp [bit,cut] at invalid)
  have a := rep.1 true false r mem
  have b := rep.1 false true r mem
  have c := rep.1 true true r mem
  simp [lhs,bit,cut] at a b c bad
  exact ⟨r,mem,by omega,by omega,by omega,by omega⟩

private theorem cost_full (rs : List Row) :
    3*(rs.filter (fun r => decide (nonzeros r=3))).length ≤ cost rs := by
  induction rs with
  | nil => simp [cost]
  | cons r rs ih =>
    by_cases h : nonzeros r=3 <;> simp [cost,h,List.filter_cons] at * <;> omega

private theorem two_bits {z : Int} {w : Nat} (positive : 0<z) (f : fits z w) :
    2≤w := by
  apply Nat.le_of_not_gt
  intro h
  have exp : w-1=0 := by omega
  have cap := f.2
  change z < Int.ofNat (2^(w-1)) at cap
  rw [exp] at cap
  change z<1 at cap
  omega

private theorem three_bits {z : Int} {w : Nat} (large : 2≤z) (f : fits z w) :
    3≤w := by
  have two := two_bits (show 0<z by omega) f
  apply Nat.le_of_not_gt
  intro h
  have eq : w=2 := by omega
  subst w
  have cap : z<2 := f.2
  omega

/-- Exact edge flags and upper-bounded decision flags each have an attained minimum
    over signed rows on their three fixed coordinates. -/
theorem minimum (rs : List Row) (exact : Bool) (a b : Nat)
    (rep : Sound rs exact) (coeff : CoefficientsFit rs a) (rhs : BoundsFit rs b) :
    (if exact then 4 else 2)≤rs.length ∧ (if exact then 12 else 6)≤cost rs ∧ 2≤a ∧ 3≤b := by
  obtain ⟨r,rm,ra,rb,rc⟩ := reject001 rep
  obtain ⟨s,sm,sa,sb,sc,srhs⟩ := reject111 rep
  have aMin := two_bits sa (coeff s sm).1
  have bMin := three_bits srhs (rhs s sm)
  let full := rs.filter (fun u => decide (nonzeros u=3))
  have rmem : r ∈ full := List.mem_filter.mpr ⟨rm,by
    simp [nonzeros,Int.ne_of_lt ra,Int.ne_of_lt rb,Int.ne_of_gt rc]⟩
  have smem : s ∈ full := List.mem_filter.mpr ⟨sm,by
    simp [nonzeros,Int.ne_of_gt sa,Int.ne_of_gt sb,Int.ne_of_gt sc]⟩
  have rsNe : r≠s := fun eq => by subst s; omega
  have length : (if exact then 4 else 2)≤full.length := by
    cases exact
    · have unique : [r,s].Nodup := by simp [rsNe]
      exact unique.length_le_of_subset (by
        intro v mem
        rcases List.mem_cons.mp mem with eq | tail
        · exact eq.symm ▸ rmem
        · exact (List.mem_singleton.mp tail).symm ▸ smem)
    · obtain ⟨t,tm,ta,tb,tc⟩ := reject010 rep
      obtain ⟨u,um,ua,ub,uc⟩ := reject100 rep
      have tmem : t ∈ full := List.mem_filter.mpr ⟨tm,by
        simp [nonzeros,Int.ne_of_lt ta,Int.ne_of_gt tb,Int.ne_of_lt tc]⟩
      have umem : u ∈ full := List.mem_filter.mpr ⟨um,by
        simp [nonzeros,Int.ne_of_gt ua,Int.ne_of_lt ub,Int.ne_of_lt uc]⟩
      have rt : r≠t := fun eq => by subst t; omega
      have ru : r≠u := fun eq => by subst u; omega
      have st : s≠t := fun eq => by subst t; omega
      have su : s≠u := fun eq => by subst u; omega
      have tu : t≠u := fun eq => by subst u; omega
      have unique : [r,s,t,u].Nodup := by simp [rsNe,rt,ru,st,su,tu]
      apply unique.length_le_of_subset
      intro v member
      simp only [List.mem_cons,List.mem_nil_iff,or_false] at member
      rcases member with rfl | rfl | rfl | rfl <;> assumption
  have support : 3*full.length≤cost rs := cost_full rs
  have fewer : full.length≤rs.length := List.length_filter_le _ rs
  refine ⟨Nat.le_trans length fewer,?_,aMin,bMin⟩
  cases exact <;> simp at length ⊢ <;> omega

end NPFormal.CutRows
