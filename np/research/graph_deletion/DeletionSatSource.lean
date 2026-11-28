import DeletionTupleGraph
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionSatSource
open DeletionTupleGraph
open TightCoverBudget (selectedCount minimum_payment_sum)
open DeletionCliqueAdapters (Core)

abbrev Tables (p : CNF) := SatIndependentSet.sourceTables p
abbrev Live (p : CNF) := ([] : List (Literal p.n))∉LocalTupleClauses.clauses p

theorem capacity_with_variables (p : CNF) (live : Live p) :
    p.n+TableIncidence.order (Tables p)≤(conflict (Tables p)).n := by
  let rows := LocalTupleClauses.clauses p
  have positive : ∀ r∈rows,1≤2^(List.length r)-1 := by
    intro r member
    have nonempty : r≠[] := fun empty => live (empty ▸ member)
    have wide := List.length_pos_iff.mpr nonempty
    have power : (2 : Nat)^1≤2^r.length := Nat.pow_le_pow_right (by decide) wide
    omega
  have floor := minimum_payment_sum rows (fun r => 2^r.length-1) 1 positive
  simp only [Nat.one_mul] at floor
  have shape := LocalTupleClauses.shape p
  have blocks := congrArg List.length shape
  simp only [List.length_map] at blocks
  have counts := congrArg (fun l : List (Nat × Nat) => (l.map Prod.snd).sum) shape
  simp only [List.map_map,Function.comp_def] at counts
  have countRows : ((Tables p).tables.map (fun t => t.tuples.length)).sum=(rows.map (fun r => 2^r.length-1)).sum :=
    counts
  have countBlocks : (Tables p).tables.length=rows.length := blocks
  change p.n+(p.n+(Tables p).tables.length)≤(LocalTupleGraph.live (Tables p)).graph.n
  rw [LocalTupleGraph.host_vertices,SatIndependentSet.capacities,List.sum_append,
    List.sum_replicate_nat,countRows,countBlocks]
  omega

theorem capacity (p : CNF) (live : Live p) :
    TableIncidence.order (Tables p)≤(conflict (Tables p)).n :=
  Nat.le_trans (Nat.le_add_left _ _) (capacity_with_variables p live)

def partition (p : CNF) (live : Live p) :
    DeletionCliqueAdapters.Partition (fan (Tables p)) (TableIncidence.order (Tables p)) :=
  DeletionTupleGraph.partition _ (LocalTupleClauses.normal p) (fun _ => rfl) (capacity p live)

theorem checker_accepts (p : CNF) (live : Live p) :
    DeletionCliqueAdapters.partitionCheck (fan (Tables p)) (owner (Tables p))=true := by
  let proof := partition p live
  exact (DeletionCliqueAdapters.partition_check_iff _ _).mpr
    ⟨proof.fits,proof.complete,proof.positive,proof.guard⟩

theorem cover_iff (p : FiniteDomainTables.Instance) (w : Vertex p → Bool) :
    TightCoverBudget.covers (baseEdges p) w ↔ VertexSubsets.cover (conflict p) w := by
  constructor
  · intro meets u v _ adjacent
    rcases (conflict_iff p u v).mpr adjacent with direct | reverse
    · exact Bool.or_eq_true_iff.mp (meets (u,v) direct)
    · exact (Bool.or_eq_true_iff.mp (meets (v,u) reverse)).elim Or.inr Or.inl
  · intro cover e member
    have joined := (edge_member_iff p e.1 e.2).mp member
    have distinct : e.1≠e.2 := fun equal => (Nat.ne_of_lt joined.1) (congrArg Fin.val equal)
    exact Bool.or_eq_true_iff.mpr (cover _ _ distinct joined.2)

def coreFromIndependent (p : FiniteDomainTables.Instance) (fits : TableIncidence.order p≤(conflict p).n) :
    WitnessEquiv (Solutions (SubsetDuality.problem .independent) (LocalTupleGraph.live p))
      {w // Core (q:=TableIncidence.order p) (fan p) w} :=
  ((SubsetDuality.reduction .independent .cover).witnesses (LocalTupleGraph.live p)).trans
    ((WitnessEquiv.refl _).restrict _ _ (by
      intro w
      change (((selectedCount w : Nat) : Int)≤((conflict p).n : Int)-(TableIncidence.order p : Int) ∧
        VertexSubsets.cover (conflict p) w) ↔ _
      change _ ↔ TightCoverBudget.covers (baseEdges p) w ∧ selectedCount w=(conflict p).n-TableIncidence.order p
      rw [← cover_iff p w]
      have budget : (((conflict p).n-TableIncidence.order p : Nat) : Int)=
          ((conflict p).n : Int)-(TableIncidence.order p : Int) := Int.ofNat_sub fits
      constructor
      · intro ⟨within,good⟩
        have floor := DeletionCliqueBudget.cover_floor (baseEdges p) (owner p) (clique_blocks p) w good
        have upper : selectedCount w≤(conflict p).n-TableIncidence.order p := by
          rw [← budget] at within
          exact Int.ofNat_le.mp within
        exact ⟨good,Nat.le_antisymm upper floor⟩
      · rintro ⟨good,exactBudget⟩
        exact ⟨by rw [exactBudget, budget]; exact Int.le_refl _,good⟩))

def coreWitnesses (p : CNF) (live : Live p) :
    WitnessEquiv (Solutions satProblem p)
      {w // Core (q:=TableIncidence.order (Tables p)) (fan (Tables p)) w} := by
  have sat := SatIndependentSet.witnesses p
  unfold SatIndependentSet.output at sat
  rw [ite_eq_right live] at sat
  exact sat.trans (coreFromIndependent (Tables p) (capacity p live))

structure Target where
  n : Nat
  graph : DeletionFan.Fan n
  budget : Int

def impossible : Target :=
  ⟨0,⟨[],fun i => Fin.elim0 i,fun _ member => nomatch member⟩,-1⟩

def liveTarget (p : CNF) : Target :=
  ⟨(conflict (Tables p)).n,fan (Tables p),((conflict (Tables p)).n-TableIncidence.order (Tables p) : Nat)⟩

def output (p : CNF) : Target :=
  if ([] : List (Literal p.n))∈LocalTupleClauses.clauses p then impossible else liveTarget p

def problem (W : {n : Nat} → DeletionFan.Fan n → Type)
    (test : {n : Nat} → (g : DeletionFan.Fan n) → Nat → W g → Prop) : Problem where
  Instance := Target
  Witness p := W p.graph
  valid p w := 0≤p.budget ∧ test p.graph p.budget.toNat w

def witnesses (W : {n : Nat} → DeletionFan.Fan n → Type)
    (test : {n : Nat} → (g : DeletionFan.Fan n) → Nat → W g → Prop)
    (exactCodec : ∀ {n q},(g : DeletionFan.Fan n) → DeletionCliqueAdapters.Partition g q →
      WitnessEquiv {w // Core (q:=q) g w} {w // test g (n-q) w}) (p : CNF) :
    WitnessEquiv (Solutions satProblem p) (Solutions (problem W test) (output p)) := by
  unfold output
  split
  · next hasEmpty =>
    have noTarget (w : Solutions (problem W test) impossible) : False := by
      have bounded : (0 : Int)≤ -1 := w.property.1
      omega
    have noSource := SatIndependentSet.impossible p hasEmpty
    exact ⟨fun w => (noSource w).elim,fun w => (noTarget w).elim,
      fun w => (noSource w).elim,fun w => (noTarget w).elim⟩
  · next live =>
    refine ((coreWitnesses p live).trans (exactCodec _ (partition p live))).trans ?_
    apply (WitnessEquiv.refl _).restrict
    intro w
    change test (fan (Tables p)) ((conflict (Tables p)).n-TableIncidence.order (Tables p)) w ↔
      0≤(((conflict (Tables p)).n-TableIncidence.order (Tables p) : Nat) : Int) ∧
      test (fan (Tables p)) (((conflict (Tables p)).n-TableIncidence.order (Tables p) : Nat) : Int).toNat w
    simp

def fanProblem (mode : DeletionFan.Mode) : Problem :=
  problem (fun g => DeletionFan.Vertex g → Bool) (fun g k w => DeletionFan.accepts g mode k w)

def portProblem : Problem := problem (fun g => DeletionPorts.Arc g → Bool) (@DeletionPorts.accepts)

def fanReduction (mode : DeletionFan.Mode) :
    ParsimoniousReduction NumericRoutes.threeSatProblem (fanProblem mode) where
  map p := output p.val
  witnesses p := witnesses _ _ (fun g d => DeletionCliqueAdapters.fanWitnesses g d mode) p.val

def portReduction : ParsimoniousReduction NumericRoutes.threeSatProblem portProblem where
  map p := output p.val
  witnesses p := witnesses _ _ DeletionCliqueAdapters.portWitnesses p.val

end NPFormal.DeletionSatSource
