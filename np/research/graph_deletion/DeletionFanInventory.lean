import DeletionPortProduct
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionFanInventory
open TightCoverBudget DeletionFan
open DeletionCliqueBudget (cliques protectedEdge cover_floor missed_edge_unprotected)
open DeletionPortInventory (missed_iff missed_member exhausts)
open DeletionPortProduct (Certificate Cover one_selected)
open DeletionPortSwitches (Islands)

structure Inventory {n : Nat} (p : Fan n) (w : Vertex p → Bool) (budget : Nat)
    (marked : Fin p.edges.length → Bool) : Prop where
  spent : selectedCount (coreMask w)+(deletedAux p w).length=budget
  satellites : (deletedAux p w).length=(missedEdges p (coreMask w)).length
  marked_misses : ∀ i∈missedEdges p (coreMask w),marked i=true
  satellite_cut : ∀ s : Satellite p,w (.inr s)=true ↔ s.1∈missedEdges p (coreMask w)

theorem inventory {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) (blocks : cliques p.edges owner)
    (fits : q≤n) (positive : ∀ i,1≤p.width i) (marked : Fin p.edges.length → Bool)
    (protects : ∀ i,marked i=false → p.width i=1 → owner (edge p i).1=owner (edge p i).2 →
      protectedEdge p.edges owner (edge p i)) (mode : Mode) (w : Vertex p → Bool)
    (valid : accepts p mode (n-q) w) : Inventory p w (n-q) marked := by
  let core := coreMask w
  let missed := missedEdges p core
  let aux := deletedAux p w
  have weighted : (missed.map p.width).sum≤aux.length := weighted_charges p mode w valid.1
  have always := minimum_payment_sum missed p.width 1 (fun i _ => positive i)
  simp only [Nat.one_mul] at always
  have missing : missed.length=(uncovered p.edges core).length := missed_edges_length p core
  have once : (uncovered p.edges core).length≤aux.length := by omega
  have limit : selectedCount core+aux.length≤n-q := valid.2
  have floor := cover_floor p.edges owner blocks _ (repair_covers p.edges core)
  have repairBound := repair_size p.edges core
  have tight : aux.length=missed.length := by omega
  have thin := single_payments_at_equality missed p.width (fun i _ => positive i) (by omega)
  let paid := missed.flatMap (bundle p)
  have unique : paid.Nodup := disjoint_bundles p missed ((List.nodup_finRange _).filter _)
  have paidFrom (s : Satellite p) : s∈paid ↔ s.1∈missed := by
    constructor
    · intro present
      obtain ⟨i,absent,slot⟩ := List.mem_flatMap.mp present
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp slot
      exact absent
    · intro absent
      exact List.mem_flatMap.mpr ⟨s.1,absent,List.mem_map.mpr ⟨s.2,List.mem_finRange _,rfl⟩⟩
  have cut (s : Satellite p) (absent : s.1∈missed) : w (.inr s)=true := by
    have ends := (missed_iff p core s.1).mp absent
    cases mode
    · exact uncovered_satellite_forest p w valid.1 s ends.1 ends.2
    · exact uncovered_satellite_bipartite p w valid.1 s ends.1 ends.2
  have inside : paid ⊆ aux := fun s present =>
    List.mem_filter.mpr ⟨satellite_member p s,cut s ((paidFrom s).mp present)⟩
  have lower (ids : List (Fin p.edges.length)) :
      ids.length≤(ids.flatMap (bundle p)).length := by
    induction ids with
    | nil => simp
    | cons i tail ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,bundle,List.length_map,List.length_finRange]
      have one := positive i
      omega
  have registered := unique.length_le_of_subset inside
  have exactPaid : paid.length=aux.length := by
    have floor : missed.length≤paid.length := lower missed
    omega
  have spent : selectedCount core+aux.length=n-q := by omega
  refine ⟨spent,tight,?_,?_⟩
  · intro i absent
    have cls := missed_edge_unprotected p.edges owner blocks fits core aux.length once limit (edge p i)
      (missed_member p core i absent)
    cases h : marked i
    · exact (cls.2 (protects i h (thin i absent) cls.1)).elim
    · rfl
  · intro s
    refine ⟨fun paidHere => (paidFrom s).mp ?_,cut s⟩
    exact exhausts paid aux unique inside exactPaid s (List.mem_filter.mpr ⟨satellite_member p s,paidHere⟩)

def repair_exact {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q)
    {w : Vertex p → Bool} (facts : Inventory p w (n-q) b.marked) : Cover p q := by
  let recovered := repair p.edges (coreMask w)
  have valid : covers p.edges recovered := repair_covers p.edges _
  have atLeast := cover_floor p.edges c.owner c.blocks recovered valid
  have atMost : selectedCount recovered≤n-q := by
    have bound := repair_size p.edges (coreMask w)
    rw [← missed_edges_length,← facts.satellites] at bound
    exact Nat.le_trans bound (Nat.le_of_eq facts.spent)
  exact ⟨recovered,valid,Nat.le_antisymm atMost atLeast⟩

/-- All feasible masks cut exactly one of the three slots on a thin
    isolated triangle, even when other components also use satellite cuts. -/
theorem one_local_cut {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q)
    {w : Vertex p → Bool} (facts : Inventory p w (n-q) b.marked)
    (i : Fin p.edges.length) (mark : b.marked i=true) :
    let s : Satellite p := ⟨i,⟨0,by rw [b.thin i mark]; decide⟩⟩
    (w (.inl (edge p i).1)).toNat + (w (.inl (edge p i).2)).toNat + (w (.inr s)).toNat=1 := by
  dsimp only
  let s : Satellite p := ⟨i,⟨0,by rw [b.thin i mark]; decide⟩⟩
  change (coreMask w (edge p i).1).toNat + (coreMask w (edge p i).2).toNat + (w (.inr s)).toNat=1
  have cuts : w (.inr s)=true ↔ coreMask w (edge p i).1=false ∧ coreMask w (edge p i).2=false :=
    (facts.satellite_cut s).trans (missed_iff p (coreMask w) i)
  have noDouble (left : coreMask w (edge p i).1=true) (right : coreMask w (edge p i).2=true) : False := by
    have repaired := one_selected c (repair_exact c facts) (i,false) mark
    change repair p.edges (coreMask w) (edge p i).1=
      (false == repair p.edges (coreMask w) (edge p i).2) at repaired
    rw [repair_keeps p.edges _ _ left,repair_keeps p.edges _ _ right] at repaired
    contradiction
  cases left : coreMask w (edge p i).1 <;> cases right : coreMask w (edge p i).2 <;>
    cases satellite : w (.inr s) <;> simp_all

end NPFormal.DeletionFanInventory
