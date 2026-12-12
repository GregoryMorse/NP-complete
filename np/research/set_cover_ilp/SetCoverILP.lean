import NPFormal.SetDuality
import NPFormal.ExactCover.IndexedExactCover
import NPFormal.GraphSubset.SetPackingSizes
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SetCoverILP
open BinaryILP IntegerSums

theorem chosen_card {n : Nat} (w : Fin n → Bool) : chosen w = VertexSubsets.card w := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have tail := ih (fun i => w i.succ)
    unfold chosen VertexSubsets.card FiniteRegions.card at tail
    rw [chosen,List.ofFn_succ,VertexSubsets.card,FiniteRegions.card,List.finRange_succ]
    cases head : w 0 <;>
      simp [head,List.filter_map,Function.comp_def,tail]

abbrev matrix (p : SetInstance) : IndexedExactCover.Instance :=
  ⟨p.elements,p.rows,fun r e => p.incidence e r⟩

abbrev obligation (p : SetInstance) (e : Fin p.elements) : Row p.rows :=
  IndexedExactCover.signedRow (matrix p) e (-1)

def budget (p : SetInstance) : Row p.rows := ⟨fun _ => 1,p.bound⟩

def rows (p : SetInstance) : List (Row p.rows) :=
  (List.finRange p.elements).map (obligation p) ++ [budget p]

def output (p : SetInstance) : BinaryILP.Instance := pack p.rows (rows p)

theorem obligation_iff (p : SetInstance) (e : Fin p.elements) (w : Fin p.rows → Bool) :
    (obligation p e).lhs w ≤ -1 ↔ ∃ r, w r = true ∧ p.incidence e r = true := by
  change (IndexedExactCover.signedRow (matrix p) e (-1)).lhs w ≤ -1 ↔ _
  rw [IndexedExactCover.signed_sum]
  have hit : 0 < IndexedExactCover.hits (matrix p) w e ↔
      ∃ r, w r = true ∧ p.incidence e r = true := by
    change 0 < (((List.finRange p.rows).filter (fun r => p.incidence e r && w r)).length) ↔ _
    rw [List.length_pos_iff_exists_mem]
    simp [and_comm]
  rw [← hit]
  omega

theorem budget_lhs (p : SetInstance) (w : Fin p.rows → Bool) :
    (budget p).lhs w = (chosen w : Int) := by
  unfold budget Row.lhs
  rw [dot_constant,chosen_card]
  simp [VertexSubsets.card,FiniteRegions.card]

theorem semantics (p : SetInstance) (w : Fin p.rows → Bool) :
    Covers p w ↔ BinaryILP.accepts (output p) w := by
  apply Iff.trans ?_ (BinaryILP.accepts_iff (output p) w).symm
  change Covers p w ↔ ∀ r ∈ rows p, r.lhs w ≤ r.rhs
  constructor
  · intro valid r member
    rcases List.mem_append.mp member with coverage | bound
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp coverage
      exact (obligation_iff p e w).mpr (valid.2 e)
    · rw [List.mem_singleton.mp bound,budget_lhs]
      exact valid.1
  · intro valid
    refine ⟨?_,fun e => (obligation_iff p e w).mp ?_⟩
    · have bounded := valid (budget p) (by simp [rows])
      rwa [budget_lhs] at bounded
    · apply valid
      exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange e))

def coverReduction : ParsimoniousReduction coverProblem BinaryILP.problem where
  map := output
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics p)

def hittingReduction : ParsimoniousReduction hittingProblem BinaryILP.problem where
  map p := output (transpose p)
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (semantics (transpose p))

theorem row_count (p : SetInstance) : (output p).rows.length = p.elements+1 := by
  simp [output,pack,rows]

theorem nonzero_count (p : SetInstance) :
    nonzeros (output p) = IndexedExactCover.incidences (matrix p) + p.rows := by
  change ((rows p).map rowNonzeros).sum = _
  simp only [rows,List.map_append,List.map_map,List.sum_append,List.map_singleton,List.sum_singleton]
  congr 1
  · unfold IndexedExactCover.incidences
    congr 1
    apply List.map_congr_left
    intro e _
    exact IndexedExactCover.row_nonzeros (matrix p) e (-1) (by decide)
  · have all : (List.finRange p.rows).filter (fun _ => true) = List.finRange p.rows :=
      List.filter_eq_self.mpr (by simp)
    change ((List.finRange p.rows).filter (fun _ => true)).length = p.rows
    rw [all,List.length_finRange]

theorem coefficient_width (p : SetInstance) :
    (output p).coefficientBits = if p.rows=0 then 1 else 2 := by
  change SignedWidths.fieldWidth (coefficientData p.rows (rows p)) = _
  have small : ∀ z ∈ coefficientData p.rows (rows p), z = -1 ∨ z = 0 ∨ z = 1 := by
    intro z member
    obtain ⟨r,present,i,rfl⟩ := (coefficient_member (rows p) z).mp member
    rcases List.mem_append.mp present with obligationRow | budgetRow
    · obtain ⟨e,_,rfl⟩ := List.mem_map.mp obligationRow
      change (-1 : Int) * bit (p.incidence e i) = -1 ∨
        (-1 : Int) * bit (p.incidence e i) = 0 ∨ (-1 : Int) * bit (p.incidence e i) = 1
      cases present : p.incidence e i <;> simp [bit,present]
    · rw [List.mem_singleton.mp budgetRow]; exact Or.inr (Or.inr rfl)
  rw [SignedWidths.field_ternary _ small]
  by_cases empty : p.rows = 0
  · rw [ite_eq_left empty]
    split
    · rename_i member
      obtain ⟨_,_,i,_⟩ := (coefficient_member (rows p) 1).mp member
      exact (Nat.not_lt_zero i.val (empty ▸ i.isLt)).elim
    · rfl
  · rw [ite_eq_right empty]
    have member := (coefficient_member (rows p) 1).mpr
      ⟨budget p,by simp [rows],⟨0,by omega⟩,rfl⟩
    simp [member]

theorem rhs_width (p : SetInstance) : (output p).rhsBits = SignedWidths.width p.bound := by
  change SignedWidths.fieldWidth (rhsData (rows p)) = _
  have values : rhsData (rows p) = List.replicate p.elements (-1) ++ [p.bound] := by
    simp only [rhsData,rows,List.map_append,List.map_map,List.map_singleton]
    change ((List.finRange p.elements).map (fun _ => (-1 : Int))) ++ [p.bound] = _
    simp [List.map_const']
  rw [values,SignedWidths.field_append,SignedWidths.field_singleton,SignedWidths.field_replicate]
  simp [SignedWidths.minus_one_width, show 1 ≤ SignedWidths.width p.bound from SignedWidths.positive _]

theorem payload_formula (p : SetInstance) :
    payload (output p) =
      p.rows*(p.elements+1)*(if p.rows=0 then 1 else 2)+(p.elements+1)*SignedWidths.width p.bound := by
  rw [payload,row_count,coefficient_width,rhs_width]
  rfl

open FiniteRegions in
theorem transpose_incidences (p : SetInstance) :
    IndexedExactCover.incidences (matrix (transpose p)) = IndexedExactCover.incidences (matrix p) := by
  change mass (List.finRange p.rows) (fun r => card (List.finRange p.elements) (fun e => p.incidence e r)) =
    mass (List.finRange p.elements) (fun e => card (List.finRange p.rows) (p.incidence e))
  simp only [FiniteRegions.card_mass]
  exact FiniteRegions.mass_swap _ _ (fun r e => FiniteRegions.indicator (p.incidence e r))

theorem hitting_nonzeros (p : SetInstance) :
    nonzeros (output (transpose p)) = IndexedExactCover.incidences (matrix p) + p.elements := by
  rw [nonzero_count,transpose_incidences]
  rfl

theorem field_minima (p : SetInstance) (a b : Nat) (aPos : 0<a) (bPos : 0<b)
    (coeff : ∀ r ∈ rows p, ∀ i, SignedWidths.fits (r.coefficient i) a)
    (rhs : ∀ r ∈ rows p, SignedWidths.fits r.rhs b) :
    (output p).coefficientBits ≤ a ∧ (output p).rhsBits ≤ b := by
  constructor
  · apply SignedWidths.field_minimum _ _ aPos
    intro z member
    obtain ⟨r,seen,i,rfl⟩ := (coefficient_member (rows p) z).mp member
    exact coeff r seen i
  · apply SignedWidths.field_minimum _ _ bPos
    intro z member
    obtain ⟨r,seen,rfl⟩ := (rhs_member (rows p) z).mp member
    exact rhs r seen

def singleton {n : Nat} (i : Fin n) : Fin n → Bool := fun j => j == i

theorem singleton_lhs {n : Nat} (r : Row n) (i : Fin n) :
    r.lhs (singleton i) = r.coefficient i := by
  unfold Row.lhs dot
  have equal : ∀ j ∈ List.finRange n,
      r.coefficient j * bit (singleton i j) = delta i (r.coefficient i) j := by
    intro j _
    by_cases same : j=i
    · subst j; simp [delta,bit,singleton]
    · simp [delta,bit,singleton,same]
  exact (total_congr _ _ _ equal).trans
    (total_point _ (List.nodup_finRange _) i (List.mem_finRange i) _)

/-- Every standalone exact inequality for a coverage obligation needs
    a negative coefficient on each allowed selected coordinate. -/
theorem obligation_nonzero_minimum (p : SetInstance) (e : Fin p.elements) (r : Row p.rows)
    (equiv : ∀ w, r.lhs w ≤ r.rhs ↔ ∃ i, w i = true ∧ p.incidence e i = true) :
    rowNonzeros (obligation p e) ≤ rowNonzeros r := by
  have rhsNegative : r.rhs < 0 := by
    have reject := equiv (fun _ => false)
    have zero : r.lhs (fun _ => false) = 0 := total_zero _ _ (by simp [bit])
    rw [zero] at reject
    simp at reject
    omega
  change rowNonzeros (IndexedExactCover.signedRow (matrix p) e (-1)) ≤ rowNonzeros r
  rw [IndexedExactCover.row_nonzeros (matrix p) e (-1) (by decide)]
  apply List.Nodup.length_le_of_subset ((List.nodup_finRange _).filter _)
  intro i seen
  have present : p.incidence e i = true := (List.mem_filter.mp seen).2
  have accepted := (equiv (singleton i)).mpr ⟨i,BEq.rfl,present⟩
  rw [singleton_lhs] at accepted
  exact List.mem_filter.mpr ⟨List.mem_finRange i,by
    simp only [decide_eq_true_eq]
    omega⟩

def fixedBudgetOutput (p : SetInstance) (replacement : Fin p.elements → Row p.rows) :
    BinaryILP.Instance :=
  pack p.rows ((List.finRange p.elements).map replacement ++ [budget p])

/-- Use the same coordinates, the registered budget row and one independently
    equivalent inequality for each indexed obligation. -/
theorem fixed_budget_minimum (p : SetInstance) (replacement : Fin p.elements → Row p.rows)
    (correct : ∀ e w, (replacement e).lhs w ≤ (replacement e).rhs ↔
      ∃ i, w i = true ∧ p.incidence e i = true) :
    let q := fixedBudgetOutput p replacement
    (output p).n = q.n ∧ (output p).rows.length = q.rows.length ∧
      nonzeros (output p) ≤ nonzeros q ∧ (output p).coefficientBits ≤ q.coefficientBits ∧
      (output p).rhsBits ≤ q.rhsBits ∧ payload (output p) ≤ payload q := by
  let q := fixedBudgetOutput p replacement
  change (output p).n = q.n ∧ (output p).rows.length = q.rows.length ∧
    nonzeros (output p) ≤ nonzeros q ∧ (output p).coefficientBits ≤ q.coefficientBits ∧
    (output p).rhsBits ≤ q.rhsBits ∧ payload (output p) ≤ payload q
  have dims : (output p).n = q.n := rfl
  have count : (output p).rows.length = q.rows.length := by
    rw [row_count]
    simp [q,fixedBudgetOutput,pack]
  have budgetMember : budget p ∈ q.rows :=
    List.mem_append_right _ (List.mem_singleton_self _)
  have coeff : (output p).coefficientBits ≤ q.coefficientBits := by
    rw [coefficient_width]
    by_cases empty : p.rows = 0
    · rw [ite_eq_left empty]
      exact q.coefficientPositive
    · rw [ite_eq_right empty,← SignedWidths.one_width]
      let i : Fin p.rows := ⟨0,by omega⟩
      exact SignedWidths.minimum _ _ q.coefficientPositive (q.coefficientsFit _ budgetMember i)
  have rhs : (output p).rhsBits ≤ q.rhsBits := by
    rw [rhs_width]
    exact SignedWidths.minimum _ _ q.rhsPositive (q.rhsFit _ budgetMember)
  have support : nonzeros (output p) ≤ nonzeros q := by
    change ((rows p).map rowNonzeros).sum ≤
      (((List.finRange p.elements).map replacement ++ [budget p]).map rowNonzeros).sum
    simp only [rows,List.map_append,List.map_map,List.sum_append,List.map_singleton,List.sum_singleton]
    apply Nat.add_le_add_right
    apply FiniteRegions.mass_le
    intro e _
    exact obligation_nonzero_minimum p e (replacement e) (correct e)
  refine ⟨dims,count,support,coeff,rhs,?_⟩
  change p.rows * (output p).rows.length * (output p).coefficientBits +
    (output p).rows.length * (output p).rhsBits ≤
      p.rows * q.rows.length * q.coefficientBits + q.rows.length * q.rhsBits
  rw [count]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ coeff) (Nat.mul_le_mul_left _ rhs)

open SetPackingBridge in
def graphCover (p : SubsetDuality.Instance) : SetInstance :=
  ⟨(edgeList p.graph).length,p.graph.n,fun e u => incident p.graph u e,p.bound⟩

open SetPackingBridge in
theorem graph_semantics (p : SubsetDuality.Instance) (w : Fin p.graph.n → Bool) :
    SubsetDuality.valid .cover p w ↔ Covers (graphCover p) w := by
  change ((VertexSubsets.card w : Int) ≤ p.bound ∧ VertexSubsets.cover p.graph w) ↔
    (chosen w : Int) ≤ p.bound ∧ ∀ e, ∃ u, w u = true ∧ incident p.graph u e = true
  rw [chosen_card]
  refine and_congr_right (fun _ => ?_)
  have endpoints (u : Fin p.graph.n) (e : Fin (edgeList p.graph).length) :
      incident p.graph u e = true ↔ ((edgeList p.graph).get e).1 = u ∨ ((edgeList p.graph).get e).2 = u := by
    rw [incident_eq]
    simp
  constructor
  · intro cover e
    let a := ((edgeList p.graph).get e).1
    let b := ((edgeList p.graph).get e).2
    have edge := edge_data p.graph e
    have distinct : a ≠ b := fun same => (Nat.ne_of_lt edge.1) (congrArg Fin.val same)
    rcases cover a b distinct edge.2 with first | second
    · exact ⟨a,first,(endpoints a e).mpr (Or.inl rfl)⟩
    · exact ⟨b,second,(endpoints b e).mpr (Or.inr rfl)⟩
  · intro covered a b distinct edge
    have ordered (u v : Fin p.graph.n) (lt : u.val < v.val) (adj : p.graph.adjacent u v = true) :
        w u = true ∨ w v = true := by
      obtain ⟨e,found⟩ := List.mem_iff_get.mp ((edge_member p.graph u v).mpr ⟨lt,adj⟩)
      obtain ⟨chosenVertex,yes,atEdge⟩ := covered e
      rcases (endpoints _ e).mp atEdge with first | second
      · have atFirst : u = chosenVertex := (congrArg Prod.fst found).symm.trans first
        exact Or.inl (atFirst ▸ yes)
      · have atSecond : v = chosenVertex := (congrArg Prod.snd found).symm.trans second
        exact Or.inr (atSecond ▸ yes)
    have different : a.val ≠ b.val := fun same => distinct (Fin.ext same)
    rcases Nat.lt_or_gt_of_ne different with first | second
    · exact ordered a b first edge
    · exact (ordered b a second ((p.graph.symmetric b a).trans edge)).symm

def graphToCover : ParsimoniousReduction (SubsetDuality.problem .cover) coverProblem where
  map := graphCover
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (graph_semantics p)

def graphToHitting : ParsimoniousReduction (SubsetDuality.problem .cover) hittingProblem where
  map p := transpose (graphCover p)
  witnesses p := (WitnessEquiv.refl _).restrict _ _ (graph_semantics p)

open SetPackingBridge in
theorem graph_incidences (p : SubsetDuality.Instance) :
    IndexedExactCover.incidences (matrix (graphCover p)) = 2*(edgeList p.graph).length := by
  rw [← incidence_total p,incidence_columns]
  rfl

end NPFormal.SetCoverILP
