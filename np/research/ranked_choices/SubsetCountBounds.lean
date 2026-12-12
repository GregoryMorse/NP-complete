import RankedFifteenBounds
import NPFormal.GraphSubset.SubsetCardinality
import NPFormal.Numeric.PositiveSubsetOrder
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetCountBounds
open SubsetDuality (Kind Instance problem valid)
open SubsetCardinality (cap conflictsFormula conflicts_truth edgeClause)
open SubsetRows (conflicts edgeCondition pairCondition source_characterization)
open GadgetSubstitution (Formula evaluate)
open CountCubes
open RankedFifteenBounds (amount)

instance (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) : Decidable (valid kind p w) := by
  cases kind <;> unfold valid VertexSubsets.independent VertexSubsets.cover VertexSubsets.clique <;> infer_instance

def truth (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) : Bool :=
  decide (valid kind p w)

theorem truth_iff (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    truth kind p w=true ↔ valid kind p w :=
  ⟨of_decide_eq_true,decide_eq_true⟩

def models (kind : Kind) (p : Instance) := count (truth kind p)

def Inactive (kind : Kind) (p : Instance) : Prop := (p.graph.n : Int)≤cap kind p

def enumeration (kind : Kind) (p : Instance) : Enumeration (Solutions (problem kind) p) :=
  (FiniteModels.filterEnumeration (CanonicalColumns.columns p.graph.n) (truth kind p)).map
    ((WitnessEquiv.refl _).restrict (fun w => truth kind p w=true) (valid kind p)
      (fun _ => ⟨of_decide_eq_true,decide_eq_true⟩))

theorem equivalent_count {A : Type} (kind : Kind) (p : Instance)
    (e : WitnessEquiv (Solutions (problem kind) p) A) [BEq A] [LawfulBEq A]
    (ee : Enumeration A) : models kind p=ee.values.length := by
  simpa only [enumeration,Enumeration.map,List.length_map,FiniteModels.filterEnumeration_length,models,count]
    using witness_count_eq e (enumeration kind p) ee

theorem inactive_count (kind : Kind) (p : Instance) (h : Inactive kind p) :
    models kind p=count (evaluate .cnf (conflictsFormula kind p)) := by
  unfold models
  congr 1
  funext w
  apply Bool.eq_iff_iff.mpr
  exact ⟨fun hW => (SubsetCardinality.inactive_valid kind p h w).mpr (of_decide_eq_true hW),
    fun hW => decide_eq_true ((SubsetCardinality.inactive_valid kind p h w).mp hW)⟩

theorem rows_width (kind : Kind) (p : Instance) :
    ∀ row ∈ conflictsFormula kind p,row.length≤2 := by
  intro row member
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp member
  exact Nat.le_refl 2

theorem conflict_upper (kind : Kind) (p : Instance) :
    models kind p≤count (evaluate .cnf (conflictsFormula kind p)) := by
  apply count_mono
  intro w live
  exact (conflicts_truth kind p w).mpr
    ((source_characterization kind p w).mp (of_decide_eq_true live)).2

theorem rejects (kind : Kind) (p : Instance) (nonempty : conflicts kind p≠[]) :
    ∃ w, evaluate .cnf (conflictsFormula kind p) w=false := by
  obtain ⟨⟨u,v⟩,member⟩ := List.exists_mem_of_ne_nil _ nonempty
  let w : Fin p.graph.n → Bool := fun _ => !SubsetDuality.isCover kind
  refine ⟨w,Bool.eq_false_iff.mpr (fun h => ?_)⟩
  have pair := (conflicts_truth kind p w).mp h (u,v) member
  cases kind <;> simp [pairCondition,w,SubsetDuality.isCover] at pair

/-- Every target with a conflict loses at least a quarter of the entire cube,
    even when its signed cardinality threshold is active. -/
theorem conflict_density (kind : Kind) (p : Instance) (nonempty : conflicts kind p≠[]) :
    models kind p+2^(p.graph.n-2)≤2^p.graph.n := by
  have more := conflict_upper kind p
  obtain ⟨w,bad⟩ := rejects kind p nonempty
  have notFull := PositiveSubsetOrder.count_lt_of_false _ w bad
  rcases CNFDensity.gap p.graph.n 2 (conflictsFormula kind p) (rows_width kind p) with eq | gap
  · omega
  · omega

theorem order_floor (kind : Kind) (p : Instance) (b : Nat) (many : amount b≤models kind p) :
    b+4≤p.graph.n := by
  have fit : models kind p≤2^p.graph.n := count_le _
  apply Nat.le_of_not_gt
  intro small
  have cap := Nat.pow_le_pow_right (by decide : 1≤(2 : Nat)) (show p.graph.n≤b+3 by omega)
  rw [Nat.pow_add] at cap
  have pos := Nat.two_pow_pos b
  unfold amount at many
  omega

theorem thin_boundary (kind : Kind) (p : Instance) (b : Nat)
    (many : amount b≤models kind p) (size : p.graph.n=b+4) : conflicts kind p=[] := by
  apply Classical.byContradiction
  intro nonempty
  have gap := conflict_density kind p nonempty
  rw [size,show b+4-2=b+2 by omega,Nat.pow_add,Nat.pow_add] at gap
  have pos := Nat.two_pow_pos b
  unfold amount at many
  omega

theorem boundary_semantics (kind : Kind) (p : Instance) (b : Nat)
    (many : amount b≤models kind p) (size : p.graph.n=b+4) (w : Fin p.graph.n → Bool) :
    valid kind p w ↔ VertexSubsets.card (SubsetCardinality.counted kind w)≤cap kind p := by
  rw [source_characterization,← SubsetCardinality.cap_condition]
  have no := thin_boundary kind p b many size
  simp [edgeCondition,no]

theorem inactive_exact (kind : Kind) (p : Instance) (b : Nat) (h : Inactive kind p)
    (same : models kind p=amount b) : b+5≤p.graph.n ∧ 3≤(conflicts kind p).length := by
  rw [inactive_count kind p h] at same
  have bound : ∀ row ∈ conflictsFormula kind p,row.length≤3 :=
    fun r hr => Nat.le_trans (rows_width kind p r hr) (by decide)
  have opt := RankedFifteenBounds.exact_minima b p.graph.n (conflictsFormula kind p) bound same
  exact ⟨opt.1,by simpa only [conflictsFormula,List.length_map] using opt.2.1⟩

theorem inactive_strict (kind : Kind) (p : Instance) (b factor : Nat) (strict : 1<factor)
    (h : Inactive kind p) (same : models kind p=amount b*factor) :
    b+6≤p.graph.n ∧ 3≤(conflicts kind p).length := by
  rw [inactive_count kind p h] at same
  have bound : ∀ row ∈ conflictsFormula kind p,row.length≤3 :=
    fun r hr => Nat.le_trans (rows_width kind p r hr) (by decide)
  have opt := RankedFifteenBounds.strict_minima b p.graph.n factor strict (conflictsFormula kind p) bound same
  exact ⟨opt.1,by simpa only [conflictsFormula,List.length_map] using opt.2.1⟩

end NPFormal.SubsetCountBounds
