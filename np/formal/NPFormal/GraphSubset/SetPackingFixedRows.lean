import NPFormal.SubsetSignatures
import NPFormal.GraphSubset.SetPackingMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SetPackingBridge

theorem graph_valid (p : Instance) (w : Fin p.rows → Bool) :
    valid p w ↔ SubsetDuality.valid .independent (toIndependent.map p) w :=
  ⟨fun ok => ((toIndependent.witnesses p).encode ⟨w,ok⟩).property,
   fun ok => ((toIndependent.witnesses p).decode ⟨w,ok⟩).property⟩

/-- With indexed rows and the identity witness map, the zero threshold exposes
    every conflict pair. The representation is independent of the threshold. -/
theorem exact_overlap_signature {u : Nat} (g : SymmetricGraphs.Instance) (has : Fin g.n → Fin u → Bool)
    (same : ∀ w, SubsetDuality.valid .independent ⟨g,0⟩ w ↔ valid ⟨u,g.n,has,0⟩ w) :
    Conflicts g has := by
  let pack : Instance := ⟨u,g.n,has,0⟩
  have sameGraph : ∀ w, SubsetDuality.valid .independent ⟨g,0⟩ w ↔
      SubsetDuality.valid .independent ⟨graph pack,0⟩ w :=
    fun w => (same w).trans (graph_valid pack w)
  intro a b different
  have signature := SubsetSignatures.signature_unique .independent g (graph pack).adjacent
    (graph pack).symmetric sameGraph a b different
  exact ((overlap_iff pack a b).symm).trans (Iff.of_eq
    (congrArg (fun edge => edge=true) ((graph_overlap pack a b different).symm.trans signature.symm)))

theorem fixed_rows_packing_minimum {u : Nat} (p : SubsetDuality.Instance) (has : Fin p.graph.n → Fin u → Bool)
    (same : ∀ w, SubsetDuality.valid .independent ⟨p.graph,0⟩ w ↔ valid ⟨u,p.graph.n,has,0⟩ w)
    (limited : TwoUsers has ∨ TriangleFree p.graph) :
    let q : Instance := ⟨u,p.graph.n,has,p.bound⟩
    (incidence p).elements≤q.elements ∧ incidences (incidence p)≤incidences q := by
  have conflicts := exact_overlap_signature p.graph has same
  rcases limited with frequency | noTriangle
  · exact two_user_minimum p has conflicts frequency
  · exact triangle_free_minimum p has conflicts noTriangle

theorem fixed_rows_intersection_edges (p : Instance)
    (adjacent : Fin p.rows → Fin p.rows → Bool) (symmetric : ∀ u v, adjacent u v=adjacent v u)
    (same : ∀ w, valid {p with bound := 0} w ↔ SubsetDuality.valid .independent ⟨⟨p.rows,adjacent,symmetric⟩,0⟩ w) :
    GraphComplements.edgeCount (graph p)=GraphComplements.edgeCount ⟨p.rows,adjacent,symmetric⟩ := by
  let neutral : Instance := {p with bound := 0}
  have semantic : ∀ w, SubsetDuality.valid .independent ⟨graph p,0⟩ w ↔
      SubsetDuality.valid .independent ⟨⟨p.rows,adjacent,symmetric⟩,0⟩ w :=
    fun w => (graph_valid neutral w).symm.trans (same w)
  exact (SubsetSignatures.signature_edges .independent (graph p) adjacent symmetric semantic).symm

end NPFormal.SetPackingBridge
