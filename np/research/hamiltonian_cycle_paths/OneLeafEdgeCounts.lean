import DirectedUndirectedPaths
import NPFormal.TemplateEdgeCounts

namespace NPFormal.OneLeafEdgeCounts

open HamiltonianMatrix FiniteGraphCounts OneLeafCyclePath

private def seam {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n short) (first n short) = true) : Edge base :=
  ⟨(zero n short,first n short),by change 0<1; decide,bridge⟩

private def pendant {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool) :
    Edge (adjacent short base) :=
  ⟨((zero n short).castSucc,Fin.last n),by change 0<n; omega,by simp [leaf_arc]⟩

private theorem seam_iff {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n short) (first n short) = true) (e : Edge base) :
    IsSeam short e.val.1 e.val.2 ↔ e = seam short base bridge := by
  constructor
  · rintro (⟨low,high⟩ | ⟨high,low⟩)
    · exact Subtype.ext (Prod.ext low high)
    · have order := e.property.1
      rw [low,high] at order
      change 1<0 at order
      omega
  · rintro rfl
    exact Or.inl ⟨rfl,rfl⟩

private noncomputable def lift {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n short) (first n short) = true) (e : Edge base) :
    Edge (adjacent short base) := by
  by_cases same : e = seam short base bridge
  · exact pendant short base
  · have off := fun yes => same ((seam_iff short base bridge e).mp yes)
    exact ⟨(e.val.1.castSucc,e.val.2.castSucc),e.property.1,by
      rw [old_arc,cut,ite_eq_right off]
      exact e.property.2⟩

private theorem lift_seam {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n short) (first n short) = true) :
    lift short base bridge (seam short base bridge) = pendant short base := by
  simp [lift]

private theorem lift_existing {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n short) (first n short) = true) (e : Edge base)
    (different : e ≠ seam short base bridge) :
    (lift short base bridge e).val = (e.val.1.castSucc,e.val.2.castSucc) := by
  simp [lift,different]

private theorem lift_injective {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n short) (first n short) = true) :
    ∀ a b, lift short base bridge a = lift short base bridge b → a = b := by
  intro a b same
  by_cases aSeam : a = seam short base bridge
  · by_cases bSeam : b = seam short base bridge
    · exact aSeam.trans bSeam.symm
    · have labels := congrArg (fun e : Edge (adjacent short base) => e.val.2.val) same
      rw [aSeam,lift_seam,lift_existing short base bridge b bSeam] at labels
      change n=b.val.2.val at labels
      exact False.elim (Nat.ne_of_lt b.val.2.isLt labels.symm)
  · by_cases bSeam : b = seam short base bridge
    · have labels := congrArg (fun e : Edge (adjacent short base) => e.val.2.val) same
      rw [bSeam,lift_seam,lift_existing short base bridge a aSeam] at labels
      change a.val.2.val=n at labels
      exact False.elim (Nat.ne_of_lt a.val.2.isLt labels)
    · have labels := congrArg Subtype.val same
      rw [lift_existing short base bridge a aSeam,lift_existing short base bridge b bSeam] at labels
      apply Subtype.ext
      apply Prod.ext
      · exact Fin.ext (congrArg (fun p : Fin (n+1) × Fin (n+1) => p.1.val) labels)
      · exact Fin.ext (congrArg (fun p : Fin (n+1) × Fin (n+1) => p.2.val) labels)

private theorem lift_surjective {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n short) (first n short) = true) :
    ∀ e, ∃ a, lift short base bridge a = e := by
  rintro ⟨⟨u,v⟩,order,on⟩
  revert order on
  refine Fin.lastCases ?_ (fun u' => ?_) u
  · intro order _
    change n < v.val at order
    have bound := v.isLt
    omega
  · refine Fin.lastCases ?_ (fun v' => ?_) v
    · intro _ on
      rw [leaf_arc] at on
      refine ⟨seam short base bridge, (lift_seam short base bridge).trans ?_⟩
      exact Subtype.ext (Prod.ext (congrArg Fin.castSucc (eq_of_beq on).symm) rfl)
    · intro order on
      rw [old_arc,cut] at on
      by_cases deleted : IsSeam short u' v'
      · rw [ite_eq_left deleted] at on
        contradiction
      · rw [ite_eq_right deleted] at on
        let prior : Edge base := ⟨(u',v'),order,on⟩
        have kept : prior ≠ seam short base bridge :=
          fun same => deleted ((seam_iff short base bridge prior).mpr same)
        exact ⟨prior, Subtype.ext (lift_existing short base bridge prior kept)⟩

/-- Cutting a present seam and attaching the single fresh leaf preserves the edge count. -/
theorem edge_count {n : Nat} (short : 2 ≤ n) (base : Fin n → Fin n → Bool)
    (bridge : base (zero n short) (first n short) = true) :
    (edges (adjacent short base)).length = (edges base).length := by
  classical
  let codec : WitnessEquiv (Edge base) (Edge (adjacent short base)) := {
    encode := lift short base bridge
    decode e := Classical.choose (lift_surjective short base bridge e)
    decode_encode e := lift_injective short base bridge _ _
      (Classical.choose_spec (lift_surjective short base bridge (lift short base bridge e)))
    encode_decode e := Classical.choose_spec (lift_surjective short base bridge e) }
  letI : BEq (Edge (adjacent short base)) := ⟨fun a b => decide (a=b)⟩
  letI : LawfulBEq (Edge (adjacent short base)) :=
    {eq_of_beq := of_decide_eq_true, rfl := of_decide_eq_self_eq_true _}
  have count := witness_count_eq codec (edgeEnumeration base) (edgeEnumeration (adjacent short base))
  simpa only [edgeEnumeration_length] using count.symm

private def graphEdges (g : HamiltonianEncoding.Instance) : Nat :=
  (edges g.adjacent).length

theorem split_edges (g : DirectedSplit.Instance) (live : 2 ≤ g.n) :
    (edges (SplitPathGraph.adjacent g.adjacent)).length =
      2*g.n+(HamiltonianBounds.arcs g.adjacent).length := by
  let template := UniformCycleTemplate.threeTemplate
  have count := TemplateEdgeCounts.edge_count (by decide : 2 ≤ 3) template g
  have same := congrArg graphEdges (UniformCycleTemplate.three_graphs_equal g live)
  have old : graphEdges (DirectedSplit.targetGraph g) = (edges (SplitPathGraph.adjacent g.adjacent)).length := by
    have target : DirectedSplit.targetGraph g =
        (⟨g.n*3,false,SplitPathGraph.adjacent g.adjacent⟩ : HamiltonianEncoding.Instance) := by
      simp only [DirectedSplit.targetGraph,ite_eq_left live]
    rw [target]
    rfl
  change graphEdges (UniformCycleTemplate.compiledGraph _ template g) = _ at count
  have internalSize : (edges template.adjacent).length = 2 := by decide
  rw [same, old, internalSize] at count
  simpa only [Nat.mul_comm g.n 2] using count

theorem target_edges (g : DirectedSplit.Instance) (live : 2 ≤ g.n) :
    (edges (DirectedUndirectedPaths.target g).adjacent).length =
      2*g.n+(HamiltonianBounds.arcs g.adjacent).length := by
  have positive : 2 ≤ g.n*3 := by omega
  have bridge : SplitPathGraph.adjacent g.adjacent (zero (g.n*3) positive) (first (g.n*3) positive) = true := by
    rw [← SplitPathGraph.zero_port live, ← SplitPathGraph.first_port live, SplitPathGraph.adjacent_ports]
    simp [SplitPathGraph.portAdjacent, SplitPathGraph.internal]
  rw [show DirectedUndirectedPaths.target g = DirectedUndirectedPaths.nontrivialTarget g live by
    simp [DirectedUndirectedPaths.target,live]]
  change (edges (adjacent positive (SplitPathGraph.adjacent g.adjacent))).length = _
  rw [edge_count positive _ bridge]
  exact split_edges g live

theorem small_size (g : DirectedSplit.Instance) (small : ¬2 ≤ g.n) :
    ((DirectedUndirectedPaths.target g).n, graphEdges (DirectedUndirectedPaths.target g)) = (2,0) := by
  have target : DirectedUndirectedPaths.target g = ⟨2,false,fun _ _ => false⟩ := by
    simp [DirectedUndirectedPaths.target,small]
  rw [target]
  decide

end NPFormal.OneLeafEdgeCounts
