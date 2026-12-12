import DeletionSatFanCounts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSatFanDecision
open DeletionFan (Mode coreMask extend extend_cover accepted_charges deletedAux)
open DeletionFanProduct (FanWords)
open DeletionSatSource (Tables Live fanProblem)
open DeletionSatPortOptimum (Widths layout Budget ThinCount)
open TightCoverBudget

abbrev one (p : CNF) : Widths p := fun _ => 1

theorem repair_of_cover {n : Nat} (edges : Edges n) (mask : Fin n → Bool)
    (covered : covers edges mask) : repair edges mask=mask := by
  have noGaps : uncovered edges mask=[] := by
    unfold uncovered
    apply List.filter_eq_nil_iff.mpr
    intro edge member
    simp [covered edge member]
  funext v
  simp [repair,noGaps,augment]

def encodeLive (p : CNF) (live : Live p) (mode : Mode) (w : Solutions satProblem p) :
    FanWords (layout p (one p)) mode (Budget p) :=
  let core := (DeletionSatFanCounts.coreForWidth p live (one p)).encode w
  ⟨extend core.val,extend_cover _ mode _ _ core.property.1 (Nat.le_of_eq core.property.2)⟩

def repairLive (p : CNF) (mode : Mode)
    (w : FanWords (layout p (one p)) mode (Budget p)) :
    DeletionPortProduct.Cover (layout p (one p)) (TableIncidence.order (Tables p)) := by
  let g := layout p (one p)
  let mask := coreMask w.val
  have charge : (uncovered g.edges mask).length≤(deletedAux g w.val).length := by
    simpa only [Nat.one_mul] using accepted_charges g mode w.val w.property.1 1 (fun _ => Nat.le_refl 1)
  have valid := decision_repair g.edges mask (Budget p) _ charge w.property.2
  have floor := DeletionCliqueBudget.cover_floor _ (DeletionTupleGraph.owner (Tables p))
    (DeletionTupleGraph.clique_blocks (Tables p)) (repair g.edges mask) valid.1
  exact ⟨repair g.edges mask,valid.1,Nat.le_antisymm valid.2 floor⟩

def decodeLive (p : CNF) (live : Live p) (mode : Mode)
    (w : FanWords (layout p (one p)) mode (Budget p)) : Solutions satProblem p :=
  (DeletionSatFanCounts.coreForWidth p live (one p)).decode (repairLive p mode w)

theorem decode_encode_live (p : CNF) (live : Live p) (mode : Mode) (w : Solutions satProblem p) :
    decodeLive p live mode (encodeLive p live mode w)=w := by
  let codec := DeletionSatFanCounts.coreForWidth p live (one p)
  have recovered : repair (layout p (one p)).edges (codec.encode w).val=(codec.encode w).val :=
    repair_of_cover _ _ (codec.encode w).property.1
  have core : repairLive p mode (encodeLive p live mode w)=codec.encode w :=
    Subtype.ext recovered
  unfold decodeLive
  rw [core]
  exact codec.decode_encode w

def signed (p : CNF) (live : Live p) (mode : Mode) :
    WitnessEquiv (Solutions (fanProblem mode) (DeletionSatDecision.output p))
      (FanWords (layout p (one p)) mode (Budget p)) := by
  unfold DeletionSatDecision.output
  rw [ite_eq_right live]
  apply (WitnessEquiv.refl _).restrict
  intro w
  change ((0 : Int)≤(Budget p : Int) ∧ DeletionFan.accepts (layout p (one p)) mode
    (Budget p : Int).toNat w) ↔ DeletionFan.accepts (layout p (one p)) mode (Budget p) w
  simp

def encode (p : CNF) (mode : Mode) (w : Solutions satProblem p) :
    Solutions (fanProblem mode) (DeletionSatDecision.output p) := by
  by_cases live : Live p
  · exact (signed p live mode).decode (encodeLive p live mode w)
  · exact (SatIndependentSet.impossible p (Classical.byContradiction live) w).elim

def decode (p : CNF) (mode : Mode) (w : Solutions (fanProblem mode) (DeletionSatDecision.output p)) :
    Solutions satProblem p := by
  by_cases live : Live p
  · exact decodeLive p live mode ((signed p live mode).encode w)
  · have empty := Classical.byContradiction live
    have impossibleWord : Solutions (fanProblem mode) DeletionSatSource.impossible := by
      simpa only [DeletionSatDecision.output,ite_eq_left empty] using w
    have bound : (0 : Int)≤ -1 := impossibleWord.property.1
    omega

theorem decode_encode (p : CNF) (mode : Mode) (w : Solutions satProblem p) :
    decode p mode (encode p mode w)=w := by
  by_cases live : Live p
  · simp only [decode,encode,dite_eq_left live,(signed p live mode).encode_decode,decode_encode_live]
  · exact (SatIndependentSet.impossible p (Classical.byContradiction live) w).elim

theorem thin_count (p : CNF) (live : Live p) :
    ThinCount p (one p)=DeletionSatIsolation.unusedCount p := by
  have equal : DeletionSatPortOptimum.marked p (one p)=(DeletionSatDivision.islands p).marked := by
    funext i
    simp [DeletionSatPortOptimum.marked,DeletionSatDivision.islands,one]
  unfold ThinCount
  rw [equal]
  exact DeletionSatDivision.marked_count p live

theorem count_law (p : CNF) (live : Live p) (mode : Mode)
    [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (FanWords (layout p (one p)) mode (Budget p))) :
    target.values.length*2^DeletionSatIsolation.unusedCount p=
      source.values.length*3^DeletionSatIsolation.unusedCount p := by
  simpa only [thin_count p live] using
    DeletionSatFanCounts.count_law p live (one p) (fun _ => Nat.le_refl 1) mode source target

theorem recover_count (p : CNF) (live : Live p) (mode : Mode)
    [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (FanWords (layout p (one p)) mode (Budget p))) :
    target.values.length*2^DeletionSatIsolation.unusedCount p/3^DeletionSatIsolation.unusedCount p=
      source.values.length := by
  rw [count_law p live mode source target]
  exact Nat.mul_div_cancel _ (Nat.pow_pos (by decide))

theorem signed_count_law (p : CNF) (live : Live p) (mode : Mode)
    [BEq (Solutions satProblem p)] [LawfulBEq (Solutions satProblem p)]
    (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (Solutions (fanProblem mode) (DeletionSatDecision.output p))) :
    target.values.length*2^DeletionSatIsolation.unusedCount p=
      source.values.length*3^DeletionSatIsolation.unusedCount p := by
  have counts := count_law p live mode source (target.map (signed p live mode))
  simpa only [Enumeration.map,List.length_map] using counts

theorem false_counts (p : CNF) (empty : ([] : List (Literal p.n))∈LocalTupleClauses.clauses p)
    (mode : Mode) (source : Enumeration (Solutions satProblem p))
    (target : Enumeration (Solutions (fanProblem mode) (DeletionSatDecision.output p))) :
    source.values.length=0 ∧ target.values.length=0 := by
  have noTarget (w : Solutions (fanProblem mode) (DeletionSatDecision.output p)) : False :=
    SatIndependentSet.impossible p empty (decode p mode w)
  constructor
  · cases source.values with
    | nil => rfl
    | cons w _ => exact (SatIndependentSet.impossible p empty w).elim
  · cases target.values with
    | nil => rfl
    | cons w _ => exact (noTarget w).elim

theorem live_sizes (p : CNF) (live : Live p) :
    let result := DeletionSatDecision.output p
    (DeletionFan.emittedVertices result.graph).length=(DeletionTupleGraph.conflict (Tables p)).n+
      (DeletionTupleGraph.baseEdges (Tables p)).length ∧
    (DeletionFan.emittedEdges result.graph).length=3*(DeletionTupleGraph.baseEdges (Tables p)).length ∧
    result.budget=(Budget p : Int) := by
  unfold DeletionSatDecision.output
  rw [ite_eq_right live]
  have sizes := DeletionSatDecision.one_copy_sizes (DeletionTupleGraph.fan (Tables p))
  exact ⟨sizes.1,sizes.2.1,rfl⟩

end NPFormal.DeletionSatFanDecision
