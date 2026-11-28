import DeletionSatIsolation
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionSatDecision
open TightCoverBudget
open DeletionSatSource (Target Tables Live liveTarget impossible problem coreWitnesses fanProblem portProblem)
open DeletionTupleGraph (conflict baseEdges owner clique_blocks)

def oneCopy {n : Nat} (g : DeletionFan.Fan n) : DeletionFan.Fan n :=
  ⟨g.edges,fun _ => 1,g.loopless⟩

def output (p : CNF) : Target :=
  if ([] : List (Literal p.n))∈LocalTupleClauses.clauses p then impossible
  else let live := liveTarget p
       ⟨live.n,oneCopy live.graph,live.budget⟩

theorem cover_iff_sat (p : CNF) (live : Live p) :
    (∃ w,covers (baseEdges (Tables p)) w ∧
      selectedCount w≤(conflict (Tables p)).n-TableIncidence.order (Tables p)) ↔
      Nonempty (Solutions satProblem p) := by
  let f := Tables p
  let codec := coreWitnesses p live
  constructor
  · rintro ⟨w,cover,within⟩
    have floor := DeletionCliqueBudget.cover_floor (baseEdges f) (owner f) (clique_blocks f) w cover
    exact ⟨codec.decode ⟨w,cover,Nat.le_antisymm within floor⟩⟩
  · rintro ⟨w⟩
    let x := codec.encode w
    exact ⟨x.val,x.property.1,Nat.le_of_eq x.property.2⟩

theorem nonempty_at_nat {n : Nat} (W : {d : Nat} → DeletionFan.Fan d → Type)
    (test : {d : Nat} → (g : DeletionFan.Fan d) → Nat → W g → Prop)
    (g : DeletionFan.Fan n) (k : Nat) :
    Nonempty (Solutions (problem W test) ⟨n,g,(k : Int)⟩) ↔ ∃ w,test g k w := by
  constructor
  · rintro ⟨w⟩
    refine ⟨w.val,?_⟩
    have accepted : test g ((k : Int).toNat) w.val := w.property.2
    simpa using accepted
  · rintro ⟨w,accepted⟩
    refine ⟨⟨w,?_⟩⟩
    change 0≤(k : Int) ∧ test g ((k : Int).toNat) w
    exact ⟨Int.natCast_nonneg k,by simpa using accepted⟩

theorem correctness (W : {n : Nat} → DeletionFan.Fan n → Type)
    (test : {n : Nat} → (g : DeletionFan.Fan n) → Nat → W g → Prop)
    (local_iff : ∀ {n : Nat} (g : DeletionFan.Fan n) (k : Nat),
      (∃ w,test (oneCopy g) k w) ↔ ∃ x,covers g.edges x ∧ selectedCount x≤k)
    (p : CNF) : Nonempty (Solutions satProblem p) ↔ Nonempty (Solutions (problem W test) (output p)) := by
  unfold output
  split
  · next empty =>
    constructor
    · rintro ⟨w⟩
      exact (SatIndependentSet.impossible p empty w).elim
    · rintro ⟨w⟩
      have impossibleBound : (0 : Int)≤ -1 := w.property.1
      omega
  · next live =>
    exact (cover_iff_sat p live).symm.trans
      ((local_iff (liveTarget p).graph _).symm.trans (nonempty_at_nat W test _ _).symm)

def fanDecision (mode : DeletionFan.Mode) :
    DecisionReduction NumericRoutes.threeSatProblem (fanProblem mode) where
  map p := output p.val
  correct p := correctness _ _ (fun g k => DeletionFan.decision (oneCopy g) mode k (fun _ => Nat.le_refl 1)) p.val

def portDecision : DecisionReduction NumericRoutes.threeSatProblem portProblem where
  map p := output p.val
  correct p := correctness _ _ (fun g k => DeletionPorts.decision (oneCopy g) k (fun _ => Nat.le_refl 1)) p.val

theorem one_copy_sizes {n : Nat} (g : DeletionFan.Fan n) :
    (DeletionFan.emittedVertices (oneCopy g)).length=n+g.edges.length ∧
    (DeletionFan.emittedEdges (oneCopy g)).length=3*g.edges.length ∧
    (DeletionPorts.emittedVertices (oneCopy g)).length=2*n ∧
    (DeletionPorts.emittedEdges (oneCopy g)).length=n+2*g.edges.length := by
  have sum : ((List.finRange (oneCopy g).edges.length).map (oneCopy g).width).sum=g.edges.length := by
    simp [oneCopy,List.map_const']
  have detours : DeletionPorts.detourSum (oneCopy g)=0 := by
    simp [DeletionPorts.detourSum,oneCopy,List.map_const']
  have ⟨fanV,fanE⟩ := DeletionFan.emitted_sizes (oneCopy g)
  have ⟨portV,portE⟩ := DeletionPorts.emitted_sizes (oneCopy g)
  rw [sum] at fanV fanE
  rw [detours] at portV portE
  change _=g.edges.length+2*g.edges.length at fanE
  change _=n+2*g.edges.length+4*0 at portE
  exact ⟨fanV,by omega,by omega,by omega⟩

/-- Coordinatewise minima within the fixed-base fan and direct-port classes
    that use at least one connector per base edge or direction. -/
theorem positive_bundle_minimum {n : Nat} (g : DeletionFan.Fan n) (positive : ∀ i,1≤g.width i) :
    (DeletionFan.emittedVertices (oneCopy g)).length≤(DeletionFan.emittedVertices g).length ∧
    (DeletionFan.emittedEdges (oneCopy g)).length≤(DeletionFan.emittedEdges g).length ∧
    (DeletionPorts.emittedVertices (oneCopy g)).length≤(DeletionPorts.emittedVertices g).length ∧
    (DeletionPorts.emittedEdges (oneCopy g)).length≤(DeletionPorts.emittedEdges g).length := by
  have lower := minimum_payment_sum (List.finRange g.edges.length) g.width 1 (fun i _ => positive i)
  simp only [Nat.one_mul,List.length_finRange] at lower
  obtain ⟨a,b,c,d⟩ := one_copy_sizes g
  obtain ⟨fanV,fanE⟩ := DeletionFan.emitted_sizes g
  obtain ⟨portV,portE⟩ := DeletionPorts.emitted_sizes g
  rw [a,b,c,d,fanV,fanE,portV,portE]
  omega

end NPFormal.DeletionSatDecision
