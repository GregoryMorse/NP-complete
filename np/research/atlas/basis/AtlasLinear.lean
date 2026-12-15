import AtlasBasis
import PseudoBooleanBridge

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasLinear
open AtlasBasis PseudoBooleanBridge

variable {n : Nat}
abbrev Record (n : Nat) := Sense × BinaryILP.Row n

/-- Left sides and senses are fixed. The same relation on right sides
    picks the tighter bound and identifies exact duplicates of equalities. -/
def stronger (x y : Record n) : Bool :=
  decide (x.1 = y.1 ∧ (∀ i, x.2.coefficient i = y.2.coefficient i) ∧
    relation x.1 x.2.rhs y.2.rhs)

theorem iff_stronger (x y : Record n) : stronger x y = true ↔
    x.1 = y.1 ∧ x.2.coefficient = y.2.coefficient ∧ relation x.1 x.2.rhs y.2.rhs := by
  simp only [stronger, decide_eq_true_eq, funext_iff]

theorem chain {s : Sense} {x y z : Int} (a : relation s x y) (b : relation s y z) :
    relation s x z := by
  cases s <;> simp only [relation] at * <;> omega

theorem laws : OrderLaws (@stronger n) where
  refl x := (iff_stronger _ _).mpr ⟨rfl,rfl,by cases x.1 <;> simp [relation]⟩
  trans := by
    intro x y z xy yz
    obtain ⟨s,a,b⟩ := (iff_stronger _ _).mp xy
    obtain ⟨t,c,d⟩ := (iff_stronger _ _).mp yz
    rw [← s] at d
    exact (iff_stronger _ _).mpr ⟨s.trans t,a.trans c,chain b d⟩

theorem antisymm (x y : Record n) (xy : stronger x y = true) (yx : stronger y x = true) : x=y := by
  rcases x with ⟨s,a,b⟩
  rcases y with ⟨t,c,d⟩
  simp only [iff_stronger] at xy yx
  obtain ⟨rfl,rfl,first⟩ := xy
  have same : b=d := by cases s <;> simp only [relation] at * <;> omega
  rw [same]

def holds (w : Fin n → Bool) (x : Record n) := relation x.1 (x.2.lhs w) x.2.rhs

theorem sound (w : Fin n → Bool) (x y : Record n) (le : stronger x y = true)
    (ok : holds w x) : holds w y := by
  obtain ⟨s,a,b⟩ := (iff_stronger _ _).mp le
  unfold holds BinaryILP.Row.lhs at *
  rw [← s, ← a]
  exact chain ok b

def tape (p : Instance) : List (Record p.base.n) :=
  (List.finRange p.base.rows.length).map (fun i => (p.sense i,p.base.rows.get i))

def kept (p : Instance) : List (Record p.base.n) := basis stronger (tape p)

theorem valid (p : Instance) (w : Fin p.base.n → Bool) :
    accepts p w ↔ ∀ r ∈ kept p, holds w r := by
  obtain ⟨subset, covers, _⟩ := computed laws (tape p)
  constructor
  · intro h r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp (subset hr)
    exact h i
  · intro h i
    obtain ⟨a, ha, rel⟩ := covers (p.sense i,p.base.rows.get i)
      (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
    exact sound w _ _ rel (h a ha)

def matrix (p : Instance) : BinaryILP.Instance where
  n := p.base.n
  rows := (kept p).map Prod.snd
  coefficientBits := p.base.coefficientBits
  coefficientPositive := p.base.coefficientPositive
  coefficientsFit := by
    intro r hr i
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ((computed laws (tape p)).1 ha)
    exact p.base.coefficientsFit _ (List.get_mem _ j) i
  rhsBits := (BinaryILP.pack p.base.n ((kept p).map Prod.snd)).rhsBits
  rhsPositive := (BinaryILP.pack p.base.n ((kept p).map Prod.snd)).rhsPositive
  rhsFit := (BinaryILP.pack p.base.n ((kept p).map Prod.snd)).rhsFit

def out (p : Instance) : Instance where
  base := matrix p
  sense i := ((kept p).get ⟨i.val,by simpa [matrix] using i.isLt⟩).1

theorem output_valid (p : Instance) (w : Fin p.base.n → Bool) :
    accepts p w ↔ accepts (out p) w := by
  rw [valid]
  change (∀ r ∈ kept p, holds w r) ↔
    ∀ i : Fin ((kept p).map Prod.snd).length,
      relation ((kept p).get ⟨i.val,by simpa using i.isLt⟩).1
        ((((kept p).map Prod.snd).get i).lhs w) (((kept p).map Prod.snd).get i).rhs
  simp only [List.get_eq_getElem, List.getElem_map]
  constructor
  · exact fun h i => h _ (List.getElem_mem (l:=kept p) (n:=i.val) (by simpa using i.isLt))
  · intro h r hr
    obtain ⟨i,_,rfl⟩ := List.mem_iff_getElem.mp hr
    exact h ⟨i, by simpa⟩

def exactPB : ParsimoniousReduction problem problem where
  map := out
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (output_valid p)

theorem upper_valid (p : BinaryILP.Instance) (w : Fin p.n → Bool) :
    BinaryILP.accepts p w ↔ BinaryILP.accepts (matrix (upperView p)) w := by
  refine (upper_iff p w).trans ((valid (upperView p) w).trans ?_)
  apply Iff.trans ?_ (BinaryILP.accepts_iff (matrix (upperView p)) w).symm
  have eq (r : Record p.n) (hr : r ∈ kept (upperView p)) : holds w r ↔ r.2.lhs w ≤ r.2.rhs := by
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ((computed laws (tape (upperView p))).1 hr)
    exact Iff.rfl
  constructor
  · intro h r hr
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
    exact (eq a ha).mp (h a ha)
  · intro h r hr
    exact (eq r hr).mpr (h r.2 (List.mem_map.mpr ⟨r, hr, rfl⟩))

def exactILP : ParsimoniousReduction BinaryILP.problem BinaryILP.problem where
  map p := matrix (upperView p)
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (upper_valid p)

theorem additive_minimum (p : Instance) (other : List (Record p.base.n))
    (ok : Justifies stronger (tape p) other) (complete : Justifies stronger other (tape p))
    (w : Record p.base.n → Nat) : ((kept p).map w).sum ≤ (other.map w).sum :=
  minimum laws _ _ ok complete w (fun x _ y xy yx => Nat.le_of_eq (congrArg w (antisymm x y xy yx)))

theorem minima (p : Instance) (other : List (Record p.base.n))
    (ok : Justifies stronger (tape p) other) (complete : Justifies stronger other (tape p)) :
    (matrix p).rows.length ≤ other.length ∧
    BinaryILP.nonzeros (matrix p) ≤ (other.map (fun x => BinaryILP.rowNonzeros x.2)).sum := by
  have one (xs : List (Record p.base.n)) : (xs.map (fun _ => 1 : Record p.base.n → Nat)).sum = xs.length := by
    induction xs with
    | nil => rfl
    | cons a xs ih => simp only [List.map_cons, List.sum_cons, List.length_cons, ih, Nat.add_comm]
  constructor
  · simp only [matrix,List.length_map]
    simpa only [one] using additive_minimum p other ok complete (fun _ => 1)
  · simp only [BinaryILP.nonzeros, matrix, List.map_map]
    exact additive_minimum p other ok complete (fun x => BinaryILP.rowNonzeros x.2)

end NPFormal.AtlasLinear
