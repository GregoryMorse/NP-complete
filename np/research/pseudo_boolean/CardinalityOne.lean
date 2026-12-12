import PseudoBooleanBridge
import SetCoverILP
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CardinalityOne
open BinaryILP IntegerSums FiniteRegions

def source (n : Nat) : PseudoBooleanBridge.Instance :=
  ⟨pack n [⟨fun _ => 1,1⟩],fun _ => .equal⟩

abbrev output (n : Nat) : BinaryILP.Instance :=
  PseudoBooleanBridge.output (source n)

abbrev one {n : Nat} (i : Fin n) : Fin n → Bool := SetCoverILP.singleton i

def pair {n : Nat} (i j : Fin n) : Fin n → Bool := fun p => p == i || p == j

theorem zero_lhs {n : Nat} (r : Row n) : r.lhs (fun _ => false) = 0 :=
  total_zero _ _ (by simp [bit])

theorem pair_lhs {n : Nat} (r : Row n) (i j : Fin n) (diff : i ≠ j) :
    r.lhs (pair i j) = r.coefficient i + r.coefficient j := by
  have summand : ∀ a ∈ List.finRange n,
      r.coefficient a * bit (pair i j a) =
        delta i (r.coefficient i) a + delta j (r.coefficient j) a := by
    intro a _
    by_cases first : a=i
    · subst a
      simp [pair,delta,bit,diff]
    · by_cases last : a=j
      · subst a
        simp [pair,delta,bit,first]
      · simp [pair,delta,bit,first,last]
  change total (List.finRange n) _ = _
  rw [total_congr _ _ _ summand,total_add,
    total_point _ (List.nodup_finRange _) i (List.mem_finRange i),
    total_point _ (List.nodup_finRange _) j (List.mem_finRange j)]

def unitRow (n : Nat) : Row n := ⟨fun _ => 1,1⟩

theorem unit_lhs {n : Nat} (w : Fin n → Bool) : (unitRow n).lhs w = (VertexSubsets.card w : Int) := by
  change dot (List.finRange n) (fun _ => 1) w = _
  rw [dot_constant,Int.one_mul]
  rfl

theorem semantics (n : Nat) (w : Fin n → Bool) :
    BinaryILP.accepts (output n) w ↔ VertexSubsets.card w = 1 := by
  have count := LinearPairs.naturalValue_int (List.finRange n) (fun _ => 1) w
  change (LinearPairs.naturalValue (List.finRange n) (fun _ => 1) w : Int) =
    dot (List.finRange n) (fun _ => 1) w at count
  rw [dot_constant,Int.one_mul] at count
  change (LinearPairs.naturalValue (List.finRange n) (fun _ => 1) w : Int) =
    (VertexSubsets.card w : Int) at count
  have semantics := LinearPairs.subsetSum_semantics (fun _ : Fin n => 1) 1 w
  refine semantics.trans ?_
  omega

theorem one_card {n : Nat} (i : Fin n) : VertexSubsets.card (one i) = 1 := by
  have equal := unit_lhs (one i)
  rw [SetCoverILP.singleton_lhs] at equal
  change (1 : Int) = (VertexSubsets.card (one i) : Int) at equal
  exact Int.ofNat_inj.mp equal.symm

theorem pair_card {n : Nat} (i j : Fin n) (different : i≠j) : VertexSubsets.card (pair i j)=2 := by
  have equal := unit_lhs (pair i j)
  rw [pair_lhs _ _ _ different] at equal
  change (2 : Int) = (VertexSubsets.card (pair i j) : Int) at equal
  exact Int.ofNat_inj.mp equal.symm

private theorem rejected_row {q : BinaryILP.Instance} {w : Fin q.n → Bool}
    (rejected : ¬BinaryILP.accepts q w) : ∃ r ∈ q.rows, r.rhs < r.lhs w := by
  apply Classical.byContradiction
  intro absent
  apply rejected
  apply (BinaryILP.accepts_iff q w).mpr
  exact fun r member => Int.le_of_not_gt (fun h => absent ⟨r,member,h⟩)

private theorem different_vertex {n : Nat} (enough : 2≤n) (i : Fin n) :
    ∃ j : Fin n, i≠j := by
  let a : Fin n := ⟨0,by omega⟩
  let b : Fin n := ⟨1,by omega⟩
  by_cases same : i=a
  · exact ⟨b,by
      intro eq
      have h := congrArg Fin.val (same.symm.trans eq)
      change 0=1 at h
      omega⟩
  · exact ⟨a,same⟩

private theorem negative_full {n : Nat} (r : Row n) (every : ∀ i, r.coefficient i≤r.rhs)
    (zero : r.rhs<0) : rowNonzeros r=n := by
  unfold rowNonzeros
  rw [List.filter_eq_self.mpr ?_,List.length_finRange]
  intro i _
  exact decide_eq_true (by have bound := every i; omega)

/-- Every column must occur in a remaining row. Count support by columns. -/
private theorem cover_nonzeros {n : Nat} (rest : List (Row n))
    (covered : ∀ i, ∃ r ∈ rest, r.coefficient i ≠ 0) :
    n ≤ (rest.map rowNonzeros).sum := by
  let active (r : Row n) (i : Fin n) := decide (r.coefficient i≠0)
  have split : (rest.map rowNonzeros).sum =
      mass (List.finRange n) (fun i => mass rest (fun r => indicator (active r i))) := by
    rw [← mass_swap rest (List.finRange n)]
    apply congrArg List.sum
    apply List.map_congr_left
    intro r _
    exact card_mass _ _
  have lower := mass_le (List.finRange n) (fun _ => 1)
    (fun i => mass rest (fun r => indicator (active r i))) (by
      intro i _
      obtain ⟨r,member,present⟩ := covered i
      rw [← card_mass]
      exact List.length_pos_of_mem (List.mem_filter.mpr ⟨member,decide_eq_true present⟩))
  have constant : mass (List.finRange n) (fun _ => 1)=n := by
    simp [mass,List.map_const',List.sum_replicate_nat]
  rwa [constant,← split] at lower

private theorem positive_width {value : Int} {bits : Nat} (positive : 0<value) (legal : 0<bits)
    (capacity : SignedWidths.fits value bits) : 2≤bits := by
  apply Nat.le_of_not_gt
  intro small
  have one : bits=1 := by omega
  subst bits
  have limit : value<1 := capacity.2
  omega

theorem parameters (n : Nat) (enough : 2≤n) :
    (output n).n=n ∧ (output n).rows.length=2 ∧ nonzeros (output n)=2*n ∧
      (output n).coefficientBits=2 ∧ (output n).rhsBits=2 ∧ payload (output n)=4*n+4 := by
  let q := LinearPairs.output (fun _ : Fin n => 1) (fun _ => 1) 1 1
  have sizes := LinearPairs.parameters (fun _ : Fin n => 1) (fun _ => 1) 1 1
  have all := LinearPairs.nonzeros (fun _ : Fin n => 1) (fun _ => 1) 1 1
  have nz : nonzeros q=2*n := by
    change nonzeros q=(List.finRange n |>.filter (fun _ => true)).length +
      (List.finRange n |>.filter (fun _ => true)).length at all
    rw [List.filter_eq_self.mpr (fun _ _ => rfl),List.length_finRange] at all
    omega
  have a : q.coefficientBits=2 := by
    change (LinearPairs.output (fun _ : Fin n => 1) (fun _ => 1) 1 1).coefficientBits=2
    rw [sizes.2.2.1,List.map_const',List.map_const',SignedWidths.field_append,
      SignedWidths.field_replicate,SignedWidths.field_replicate]
    simp [show n≠0 from by omega,SignedWidths.one_width,SignedWidths.minus_one_width]
  have b : q.rhsBits=2 := by
    change (LinearPairs.output (fun _ : Fin n => 1) (fun _ => 1) 1 1).rhsBits=2
    rw [sizes.2.2.2,show ([1,-1] : List Int)=[1]++[-1] from rfl,SignedWidths.field_append,
      SignedWidths.field_singleton,SignedWidths.field_singleton,SignedWidths.one_width,SignedWidths.minus_one_width]
    rfl
  change q.n=n ∧ q.rows.length=2 ∧ nonzeros q=2*n ∧ q.coefficientBits=2 ∧ q.rhsBits=2 ∧ payload q=4*n+4
  refine ⟨rfl,sizes.2.1,nz,a,b,?_⟩
  change n*q.rows.length*q.coefficientBits+q.rows.length*q.rhsBits = 4*n+4
  rw [sizes.2.1,a,b]
  omega

private theorem split_member {A : Type} (xs : List A) (a : A) (member : a∈xs) :
    ∃ left right, xs = left ++ a::right := by
  induction xs with
  | nil => simp at member
  | cons first tail ih =>
    rcases List.mem_cons.mp member with atFirst | inTail
    · subst first
      exact ⟨[],tail,rfl⟩
    · obtain ⟨left,right,form⟩ := ih inTail
      exact ⟨first::left,right,congrArg (first::·) form⟩

/-- No restriction on the number, signs or magnitudes of competing rows.
    All systems use the original Boolean labels and the exact predicate. -/
theorem minimum (q : BinaryILP.Instance) (enough : 2≤q.n)
    (correct : ∀ w, BinaryILP.accepts q w ↔ VertexSubsets.card w=1) :
    ILPCosts.Below (output q.n) q := by
  have single : ∀ r ∈ q.rows, ∀ i, r.coefficient i≤r.rhs := by
    intro r member i
    have a := (correct (one i)).mpr (one_card i)
    have b := (BinaryILP.accepts_iff q (one i)).mp a r member
    rwa [SetCoverILP.singleton_lhs] at b
  have zeroRejected : ¬BinaryILP.accepts q (fun _ => false) := by
    rw [correct]
    have h := unit_lhs (fun _ : Fin q.n => false)
    rw [zero_lhs] at h
    omega
  obtain ⟨first,member,negative⟩ := rejected_row zeroRejected
  rw [zero_lhs] at negative
  obtain ⟨left,right,tape⟩ := split_member q.rows first member
  let rest := left ++ right
  have rejectsPair (i : Fin q.n) : ∃ r ∈ rest, 0<r.coefficient i ∧ 0<r.rhs := by
    obtain ⟨j,diff⟩ := different_vertex enough i
    have notPair : ¬BinaryILP.accepts q (pair i j) := by rw [correct,pair_card _ _ diff]; decide
    obtain ⟨r,rMem,less⟩ := rejected_row notPair
    rw [pair_lhs _ _ _ diff] at less
    have ai := single r rMem i
    have aj := single r rMem j
    have different : r≠first := by
      intro equal
      subst r
      omega
    have inside : r ∈ rest := by
      rw [tape] at rMem
      rcases List.mem_append.mp rMem with l | tail
      · exact List.mem_append.mpr (.inl l)
      · exact List.mem_append.mpr (.inr ((List.mem_cons.mp tail).resolve_left different))
    exact ⟨r,inside,by omega,by omega⟩
  have full := negative_full first (single first member) negative
  have covered := cover_nonzeros rest (fun i => by
    obtain ⟨r,mem,positive,_⟩ := rejectsPair i
    exact ⟨r,mem,Int.ne_of_gt positive⟩)
  let i : Fin q.n := ⟨0,by omega⟩
  obtain ⟨r,belongs,aPos,bPos⟩ := rejectsPair i
  have onTape : r ∈ q.rows := by
    rw [tape]
    rcases List.mem_append.mp (show r∈left++right from belongs) with l | rr
    · exact List.mem_append.mpr (.inl l)
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ rr))
  have rowBound : 2≤q.rows.length := by
    have positive := List.length_pos_of_mem belongs
    change 0<(left++right).length at positive
    rw [tape,List.length_append,List.length_cons]
    rw [List.length_append] at positive
    omega
  have supportBound : 2*q.n ≤ nonzeros q := by
    unfold nonzeros
    rw [tape,List.map_append,List.sum_append,List.map_cons,List.sum_cons,full]
    change q.n ≤ ((left++right).map rowNonzeros).sum at covered
    rw [List.map_append,List.sum_append] at covered
    omega
  have aBound := positive_width aPos q.coefficientPositive (q.coefficientsFit r onTape i)
  have bBound := positive_width bPos q.rhsPositive (q.rhsFit r onTape)
  have ⟨hn,hm,hz,ha,hb,hp⟩ := parameters q.n enough
  have payloadBound := Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left q.n rowBound) aBound)
    (Nat.mul_le_mul rowBound bBound)
  refine ⟨Nat.le_of_eq hn,hm ▸ rowBound,hz ▸ supportBound,ha ▸ aBound,hb ▸ bBound,?_⟩
  rw [hp]
  change 4*q.n+4 ≤ q.n*q.rows.length*q.coefficientBits+q.rows.length*q.rhsBits
  rwa [show q.n*2*2=4*q.n by omega] at payloadBound

end NPFormal.CardinalityOne
