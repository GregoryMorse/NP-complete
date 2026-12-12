import SatCycleSuffixes
import SatPortSizes
import SplitArcCardinality
import OneLeafEdgeCounts
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.SatCycleSuffixSizes
open TypedGraphRoutes SatCycleSuffixes PortGraph PortNumbering

private theorem no_numbered_loop {ws : List Nat} {m : Nat} (live : ws≠[])
    (t : Tape (Width ws) m) (mandatory : Bool) (u : Fin (Order ws m)) :
    numbered live t mandatory u u=false := by
  let huge : 0<ws.length := List.length_pos_iff.mpr live
  apply Bool.eq_false_iff.mpr
  intro same
  have self := of_decide_eq_true same
  cases h : (labelsEquiv ws m live).decode u with
  | spine i =>
    rw [h] at self
    change i=Fin.last ws.length ∧ i=0 at self
    have a := congrArg Fin.val self.1
    have b := congrArg Fin.val self.2
    simp only [Fin.val_last,Fin.val_zero] at a b
    omega
  | row j a =>
    rw [h] at self
    change (j=j ∧ line mandatory (t.positive j) a.val a.val) at self
    rcases self.2.1 with h | h <;> omega
  | clause _ =>
    rw [h] at self
    exact self

private theorem sparse_count {ws : List Nat} {m : Nat} (live : ws≠[])
    (t : Tape (Width ws) m) (mandatory : Bool) :
    (HamiltonianBounds.arcs (PortGraphs.sparseAdjacent live t mandatory)).length =
      (emitNumbered live t mandatory).length := by
  have same : PortGraphs.sparseAdjacent live t mandatory =
      SplitArcTape.edgeAdj (emitNumbered live t mandatory) := by
    funext u v
    apply Bool.eq_iff_iff.mpr
    rw [PortGraphs.sparseAdjacent,List.contains_iff_mem]
    change (u,v) ∈ emitNumbered live t mandatory ↔
      decide ((u,v) ∈ emitNumbered live t mandatory)=true
    exact ⟨decide_eq_true,of_decide_eq_true⟩
  rw [same]
  refine SplitArcCardinality.tape_length _ (emitNumbered_nodup live t mandatory) ?_
  rintro ⟨u,v⟩ found equal
  change u=v at equal
  subst v
  have loop := (emitNumbered_iff live t mandatory u u).mp found
  rw [no_numbered_loop live t mandatory u] at loop
  contradiction

def exactOrder (f : CNF) : Nat :=
  if ExactOneEmission.bad f then 0 else if f.n=0 then 2 else
    3*f.n+10*f.clauses.length+16*SatPortSizes.pins f+42*SatPortSizes.gates f+1

def exactArcs (f : CNF) : Nat :=
  if ExactOneEmission.bad f then 0 else if f.n=0 then 2 else
    6*f.n+21*f.clauses.length+33*SatPortSizes.pins f+87*SatPortSizes.gates f+1

theorem exact_source (f : CNF) :
    let g := directedView.map ((SatPorts.exact true).map f)
    g.n=exactOrder f ∧ (HamiltonianBounds.arcs g.adjacent).length=exactArcs f ∧
      ∀ u, g.adjacent u u=false := by
  dsimp only
  by_cases ok : ExactOneEmission.bad f=false
  · by_cases zero : f.n=0
    · have dead : ¬ 0<f.n := by omega
      have mapped : (SatPorts.exact true).map f=SatPorts.emptyConjunction true := by
        simp only [SatPorts.exact,SatPorts.output,dite_eq_left ok,dite_eq_right dead]
      rw [mapped]
      simp only [exactOrder,exactArcs,ok,Bool.false_eq_true,ite_false,ite_eq_left zero]
      decide
    · have live : 0<f.n := by omega
      let tape := SatPortClauses.tripleInput f ok
      let order := SatPortClauses.rowOrder f ok
      have tapeLive : 0<tape.n := SatPorts.exactInput_live f ok live
      have mapped : (SatPorts.exact true).map f=PortGraphs.graph true tape order true tapeLive := by
        simp only [SatPorts.exact,SatPorts.output,dite_eq_left ok,dite_eq_left live,ite_true]
        rfl
      rw [mapped]
      simp only [exactOrder,exactArcs,ok,Bool.false_eq_true,ite_false,ite_eq_right zero]
      have widthsLive := PortGraphs.liveWidths tape order tapeLive
      have sizes := SatPortSizes.live_exact_sizes f ok live
      refine ⟨sizes.1,?_,?_⟩
      · change (HamiltonianBounds.arcs (PortGraphs.sparseAdjacent widthsLive (PortTape.tape tape order) true)).length=_
        exact (sparse_count widthsLive (PortTape.tape tape order) true).trans sizes.2
      · intro u
        change PortGraphs.sparseAdjacent widthsLive (PortTape.tape tape order) true u u=false
        rw [PortGraphs.sparse_correct]
        exact no_numbered_loop widthsLive (PortTape.tape tape order) true u
  · have bad := Bool.eq_true_of_ne_false ok
    have mapped : (SatPorts.exact true).map f=SatPorts.impossible true := by
      exact dite_eq_right ok
    rw [mapped]
    simp only [exactOrder,exactArcs,bad,ite_true]
    decide

theorem path_sizes (g : (cycleProblem true).Instance)
    (loopless : ∀ u, g.val.adjacent u u=false) :
    let out := directedPath.map g
    let N := g.val.n
    let M := (HamiltonianBounds.arcs g.val.adjacent).length
    out.n=(if 2≤N then N+1 else 2) ∧
      (HamiltonianBounds.arcs out.adjacent).length=(if 2≤N then M else 0) := by
  have order := DirectedCyclePaths.graph_order (directedView.map g)
  refine ⟨order,?_⟩
  by_cases live : 2≤g.val.n
  · rw [ite_eq_left live]
    exact SplitArcCardinality.preserved (directedView.map g) live loopless
  · have small : DirectedCyclePaths.graph (directedView.map g)=DirectedCyclePaths.emptyGraph := dite_eq_right live
    change (HamiltonianBounds.arcs (DirectedCyclePaths.graph (directedView.map g)).adjacent).length=_
    rw [small,ite_eq_right live]
    decide

theorem undirected_path_sizes (g : (cycleProblem true).Instance) :
    let out := (undirectedPath.map g).val
    let N := g.val.n
    let M := (HamiltonianBounds.arcs g.val.adjacent).length
    out.n=(if 2≤N then 3*N+1 else 2) ∧
      (FiniteGraphCounts.edges out.adjacent).length=(if 2≤N then 2*N+M else 0) := by
  by_cases live : 2≤g.val.n
  · simp only [ite_eq_left live]
    exact ⟨DirectedUndirectedPaths.vertices (directedView.map g) live,
      OneLeafEdgeCounts.target_edges (directedView.map g) live⟩
  · simp only [ite_eq_right live]
    constructor
    · exact congrArg Prod.fst (OneLeafEdgeCounts.small_size (directedView.map g) live)
    · exact congrArg Prod.snd (OneLeafEdgeCounts.small_size (directedView.map g) live)

theorem longest_path_sizes (g : (cycleProblem true).Instance) :
    let out := longestPath.map (undirectedPath.map g)
    let N := g.val.n
    let M := (HamiltonianBounds.arcs g.val.adjacent).length
    out.n=(if 2≤N then 3*N+1 else 2) ∧ out.minimum=out.n ∧
      (FiniteGraphCounts.edges out.adjacent).length=(if 2≤N then 2*N+M else 0) := by
  have before := undirected_path_sizes g
  have after := RegisteredLongestPath.parameters (undirectedPath.map g).val
  have positive : 1≤(undirectedPath.map g).val.n := by
    rw [before.1]
    split <;> omega
  rw [Nat.max_eq_right positive] at after
  exact ⟨after.1.trans before.1,after.2.1.trans after.1.symm,after.2.2.trans before.2⟩

theorem split_sizes (g : (cycleProblem true).Instance) :
    let out := (split.map g).val
    let N := g.val.n
    let M := (HamiltonianBounds.arcs g.val.adjacent).length
    out.n=(if 2≤N then 3*N else 0) ∧
      (FiniteGraphCounts.edges out.adjacent).length=(if 2≤N then 2*N+M else 0) :=
  ⟨SplitCycleDestinations.split_order (directedView.map g),
    SplitCycleDestinations.longest_edges (directedView.map g)⟩

theorem exact_undirected_sizes (f : CNF) :
    let g := ((SatPorts.exact false).map f).val
    let N := exactOrder f
    let M := exactArcs f
    (g.n,(FiniteGraphCounts.edges g.adjacent).length) =
      if ExactOneEmission.bad f then (0,0) else if f.n=0 then (3,3) else (3*N,2*N+M) := by
  dsimp only
  by_cases ok : ExactOneEmission.bad f=false
  · by_cases zero : f.n=0
    · simp only [ok,Bool.false_eq_true,ite_false,ite_eq_left zero]
      have sizes := empty_true_sizes f ok zero
      exact Prod.ext sizes.1 sizes.2.1
    · have live : 0<f.n := by omega
      rw [direct_live_or_false f (.inl live)]
      have base := exact_source f
      have order : ((SatPorts.exact true).map f).val.n=exactOrder f := base.1
      have nLarge : 2≤((SatPorts.exact true).map f).val.n := by
        rw [order,exactOrder,ok]
        simp only [Bool.false_eq_true,ite_false,ite_eq_right zero]
        omega
      have sizes := split_sizes ((SatPorts.exact true).map f)
      simp only [ite_eq_left nLarge,ok,Bool.false_eq_true,ite_false,ite_eq_right zero] at sizes ⊢
      have arcs : (HamiltonianBounds.arcs ((SatPorts.exact true).map f).val.adjacent).length=exactArcs f := base.2.1
      exact Prod.ext (sizes.1.trans (congrArg (3*·) order))
        (sizes.2.trans (by rw [arcs,order]))
  · have bad := Bool.eq_true_of_ne_false ok
    have mapped : (SatPorts.exact false).map f=SatPorts.impossible false := dite_eq_right ok
    rw [mapped,bad]
    rfl

theorem fixed_positions (g : (cycleProblem true).Instance) :
    let out := fixedPath.map g
    out.graph=directedPath.map g ∧ out.start.val=0 ∧ out.finish.val=out.graph.n-1 :=
  ⟨rfl,rfl,rfl⟩

theorem longest_cycle_sizes (g : SymmetricGraphs.Instance) :
    let out := longestCycle.map g
    out.n=g.n ∧ out.minimum=g.n ∧
      (FiniteGraphCounts.edges out.adjacent).length=(FiniteGraphCounts.edges g.adjacent).length :=
  ⟨rfl,rfl,rfl⟩

theorem zero_one_sizes (f : CNF) :
    let N := ((SatPorts.exact false).map f).val.n
    let out := (HamiltonianCosts.reduction true).map (symmetricSat.map f)
    out.n=N ∧ WeightedTours.pairs out=N*(N-1)/2 ∧ out.weightBits=1 ∧ out.budget=0 ∧
      out.budgetBits=1 ∧ WeightedTours.payload out=N*(N-1)/2+1 := by
  have size := HamiltonianCosts.zero_one_parameters (symmetricOutput f)
  have same := congrArg (fun g : (cycleProblem false).Instance => g.val.n) (symmetric_graph f)
  change (symmetricOutput f).n=((SatPorts.exact false).map f).val.n at same
  exact ⟨same,(congrArg (fun n => n*(n-1)/2) same),size.2.1,size.2.2.1,size.2.2.2.1,
    size.2.2.2.2.trans (congrArg (fun n => n*(n-1)/2+1) same)⟩

theorem metric_sizes (f : CNF) :
    let N := ((SatPorts.exact false).map f).val.n
    let out := (HamiltonianCosts.reduction false).map (symmetricSat.map f)
    out.n=N ∧ WeightedTours.pairs out=N*(N-1)/2 ∧ out.weightBits=2 ∧ out.budget=N ∧
      out.budgetBits=BinaryWidths.width N ∧ WeightedTours.payload out=N*(N-1)/2*2+BinaryWidths.width N := by
  have size := HamiltonianCosts.metric_parameters (symmetricOutput f)
  have same := congrArg (fun g : (cycleProblem false).Instance => g.val.n) (symmetric_graph f)
  change (symmetricOutput f).n=((SatPorts.exact false).map f).val.n at same
  exact ⟨same,(congrArg (fun n => n*(n-1)/2) same),size.2.1,size.2.2.1.trans same,
    size.2.2.2.1.trans (congrArg BinaryWidths.width same),
    size.2.2.2.2.trans (congrArg (fun n => n*(n-1)/2*2+BinaryWidths.width n) same)⟩

end NPFormal.SatCycleSuffixSizes
