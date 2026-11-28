import NPFormal.TemplateEdgeCounts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.TemplateCostBounds
open PermutationMatrix HamiltonianMatrix TraversalNeighbors UniformCycleTemplate FiniteGraphCounts

theorem three_edges : (edges threeTemplate.adjacent).length=2 := by decide

theorem split_parameters (g : DirectedSplit.Instance) (large : 2≤g.n) :
    (DirectedSplit.targetGraph g).n=g.n*3 ∧
      (edges (DirectedSplit.targetGraph g).adjacent).length=g.n*2+(HamiltonianBounds.arcs g.adjacent).length := by
  have count := TemplateEdgeCounts.edge_count (by decide : 2≤3) threeTemplate g
  rw [three_graphs_equal g large,three_edges] at count
  exact ⟨DirectedSplit.vertices g large,count⟩

theorem small_parameters (g : DirectedSplit.Instance) (small : ¬2≤g.n) :
    (DirectedSplit.targetGraph g).n=0 ∧ (edges (DirectedSplit.targetGraph g).adjacent).length=0 := by
  rw [DirectedSplit.targetGraph,ite_eq_right small]
  exact ⟨rfl,rfl⟩

theorem nonport_neighbors {n k : Nat} (large : 2≤k) (t : Template k)
    (source : Fin n → Fin n → Bool) (u : Fin n) (r : Fin k)
    (notIn : r≠TemplateEdgeCounts.inPort k large) (notOut : r≠TemplateEdgeCounts.outPort k large)
    (v : Fin n × Fin k) (edge : portAdjacent t source (u,r) v=true) :
    v.1=u ∧ t.adjacent r v.2=true := by
  have cases : (u == v.1 && t.adjacent r v.2)=true ∨
      crossing source (u,r) v=true ∨ crossing source v (u,r)=true := by
    simpa only [portAdjacent,Bool.or_eq_true,or_assoc] using edge
  rcases cases with inside | front | back
  · have fields : u=v.1 ∧ t.adjacent r v.2=true := by
      simpa only [Bool.and_eq_true,beq_iff_eq] using inside
    exact ⟨fields.1.symm,fields.2⟩
  · exact False.elim (notOut ((TemplateEdgeCounts.crossing_true large source (u,r) v).mp front).1)
  · exact False.elim (notIn ((TemplateEdgeCounts.crossing_true large source v (u,r)).mp back).2.1)

theorem internal_edge_minimum (k : Nat) (portsDistinct : 2≤k) (t : Template k)
    (correct : Correct (by omega) t) : 2≤(edges t.adjacent).length := by
  have three := size_lower_bound k portsDistinct t correct
  obtain ⟨ordinary⟩ := (correct TwoPortObstruction.twoCycle (by decide)).mp TwoPortObstruction.two_cycle_positive
  let target := compiledGraph (by omega) t TwoPortObstruction.twoCycle
  have targetLarge : 3≤target.n := by change 3≤2*k; omega
  let w := (HamiltonianEncoding.sourceWitnesses target targetLarge).encode ordinary
  let p := w.val
  have traversal : Traversal target.adjacent p.val := w.property.2.1
  let coordinate := TemplateEdgeCounts.coordinates 2 k portsDistinct
  let middle : Fin k := ⟨1,by omega⟩
  let vertex := coordinate.encode ((0 : Fin 2),middle)
  obtain ⟨i,atVertex⟩ := p.property.2 vertex
  let a := p.val (next i)
  let b := p.val (previous i)
  have different : a≠b := by
    intro same
    exact next_ne_previous targetLarge i (p.property.1 _ _ same)
  have front := traversal i
  have back := traversal_previous (by omega) target.adjacent
    (TemplateEdgeCounts.symmetric portsDistinct t TwoPortObstruction.twoCycle) p traversal i
  rw [atVertex] at front back
  change portAdjacent t TwoPortObstruction.twoCycle.adjacent
    (coordinate.decode (coordinate.encode ((0 : Fin 2),middle))) (coordinate.decode a)=true at front
  change portAdjacent t TwoPortObstruction.twoCycle.adjacent
    (coordinate.decode (coordinate.encode ((0 : Fin 2),middle))) (coordinate.decode b)=true at back
  rw [coordinate.decode_encode] at front back
  have notIn : middle≠TemplateEdgeCounts.inPort k portsDistinct := by
    intro same
    have values := congrArg Fin.val same
    change 1=0 at values
    omega
  have notOut : middle≠TemplateEdgeCounts.outPort k portsDistinct := by
    intro same
    have values := congrArg Fin.val same
    change 1=k-1 at values
    omega
  have first := nonport_neighbors portsDistinct t TwoPortObstruction.twoCycle.adjacent (0 : Fin 2) middle notIn notOut
    (coordinate.decode a) front
  have second := nonport_neighbors portsDistinct t TwoPortObstruction.twoCycle.adjacent (0 : Fin 2) middle notIn notOut
    (coordinate.decode b) back
  have slotsDifferent : (coordinate.decode a).2≠(coordinate.decode b).2 := by
    intro same
    have decoded : coordinate.decode a=coordinate.decode b :=
      Prod.ext (first.1.trans second.1.symm) same
    have actual := congrArg coordinate.encode decoded
    rw [coordinate.encode_decode a,coordinate.encode_decode b] at actual
    exact different actual
  exact FiniteEdgeCodes.two_edges t.adjacent t.symmetric t.noLoops middle
    (coordinate.decode a).2 (coordinate.decode b).2 slotsDifferent first.2 second.2

theorem simultaneous_optimum (k : Nat) (portsDistinct : 2≤k) (t : Template k)
    (correct : Correct (by omega) t) (g : DirectedSplit.Instance) (large : 2≤g.n) :
    (DirectedSplit.targetGraph g).n≤(compiledGraph (by omega) t g).n ∧
      (edges (DirectedSplit.targetGraph g).adjacent).length≤(edges (compiledGraph (by omega) t g).adjacent).length := by
  constructor
  · exact vertex_optimum k portsDistinct t correct g large
  · rw [(split_parameters g large).2,TemplateEdgeCounts.edge_count portsDistinct t g]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left g.n (internal_edge_minimum k portsDistinct t correct)) _

end NPFormal.TemplateCostBounds
