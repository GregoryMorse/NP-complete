import DeletionPorts
import DeletionCliqueBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortInventory
open TightCoverBudget DeletionCliqueBudget DeletionPorts
open DeletionFan (Fan edge edge_member missedEdges missed_edges_length)

theorem missed_iff {n : Nat} (p : Fan n) (mask : Fin n → Bool) (i : Fin p.edges.length) :
    i∈missedEdges p mask ↔ mask (edge p i).1=false ∧ mask (edge p i).2=false := by
  simp [missedEdges]

theorem missed_member {n : Nat} (p : Fan n) (mask : Fin n → Bool) (i : Fin p.edges.length)
    (missed : i∈missedEdges p mask) : edge p i∈uncovered p.edges mask :=
  (uncovered_membership _ _ _).mpr ⟨edge_member p i,(missed_iff p mask i).mp missed⟩

theorem direct_member {n : Nat} (p : Fan n) (side : Direction p) :
    Arc.direct side∈auxiliary p :=
  List.mem_flatMap.mpr ⟨side,direction_member p side,List.mem_cons_self⟩

theorem detour_members {n : Nat} (p : Fan n) (d : Detour p) :
    Arc.first d∈auxiliary p ∧ Arc.last d∈auxiliary p := by
  obtain ⟨side,index⟩ := d
  constructor <;> apply List.mem_flatMap.mpr <;>
    refine ⟨side,direction_member p side,List.mem_cons_of_mem _ (List.mem_flatMap.mpr
      ⟨index,List.mem_finRange _,?_⟩)⟩ <;> simp

theorem charged_direct_deleted {n : Nat} (p : Fan n) (w : Arc p → Bool)
    (acyclic : DAG p w) (i : Fin p.edges.length) (missed : i∈missedEdges p (coreMask w)) :
    Arc.direct (chargedSide p w i)∈deletedAux p w := by
  have ends := (missed_iff p (coreMask w) i).mp missed
  exact payment_selected p w _ (charged_side_blocked p w i acyclic ends.1 ends.2) _ List.mem_cons_self

theorem charged_side_always_distinct {n : Nat} (p : Fan n) (w : Arc p → Bool) :
    Function.Injective (fun i => Arc.direct (chargedSide p w i)) := by
  intro i j same
  have sides := Arc.direct.inj same
  exact congrArg Prod.fst sides

theorem exhausts {A : Type} (paid actual : List A) (unique : paid.Nodup)
    (inside : paid ⊆ actual) (tight : paid.length=actual.length)
    (a : A) (member : a∈actual) : a∈paid := by
  classical
  by_cases found : a∈paid
  · exact found
  · have many := (List.nodup_cons.mpr ⟨found,unique⟩).length_le_of_subset (l₂:=actual) (by
      intro x present
      rcases List.mem_cons.mp present with rfl | earlier
      · exact member
      · exact inside earlier)
    simp only [List.length_cons] at many
    omega

/-- Tight cut accounting with arbitrary positive connector widths.
    Only thin, unprotected edges can be missed. Their direct cuts
    exhaust the auxiliary deletions, so every detour remains intact. -/
structure Inventory {n : Nat} (p : Fan n) (w : Arc p → Bool) (k : Nat)
    (marked : Fin p.edges.length → Bool) : Prop where
  spent : selectedCount (coreMask w)+(deletedAux p w).length=k
  extra : (deletedAux p w).length=(missedEdges p (coreMask w)).length
  marked_misses : ∀ i∈missedEdges p (coreMask w),marked i=true
  detours_clear : ∀ d,w (.first d)=false ∧ w (.last d)=false
  connector : ∀ side,w (.direct side)=true ↔
    side.1∈missedEdges p (coreMask w) ∧ side=chargedSide p w side.1

theorem inventory {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) (blocks : cliques p.edges owner)
    (possible : q≤n) (positive : ∀ i,1≤p.width i) (marked : Fin p.edges.length → Bool)
    (protects : ∀ i,marked i=false → p.width i=1 → owner (edge p i).1=owner (edge p i).2 →
      protectedEdge p.edges owner (edge p i))
    (w : Arc p → Bool) (valid : accepts p (n-q) w) : Inventory p w (n-q) marked := by
  let core := coreMask w
  let missed := missedEdges p core
  let aux := deletedAux p w
  have charge := accepted_charges p w valid.1 1 positive positive
  simp only [Nat.one_mul] at charge
  change (uncovered p.edges core).length≤aux.length at charge
  have budget : selectedCount core+aux.length≤n-q := valid.2
  have floor := cover_floor p.edges owner blocks _ (repair_covers p.edges core)
  have repairBound := repair_size p.edges core
  have count : missed.length=(uncovered p.edges core).length := missed_edges_length p core
  have extra : aux.length=missed.length := by omega
  have spent : selectedCount core+aux.length=n-q := by omega
  let paid := missed.map (fun i => Arc.direct (chargedSide p w i))
  have unique : paid.Nodup :=
    ((List.nodup_finRange _).filter _).map _ (fun _ _ distinct equal =>
      distinct (charged_side_always_distinct p w equal))
  have within : paid ⊆ aux := by
    intro a included
    obtain ⟨i,bad,rfl⟩ := List.mem_map.mp included
    exact charged_direct_deleted p w valid.1 i bad
  have tight : paid.length=aux.length := by simp [paid,extra]
  have paid_only (a : Arc p) (member : a∈auxiliary p) (cut : w a=true) :
      ∃ i∈missed,Arc.direct (chargedSide p w i)=a :=
    List.mem_map.mp (exhausts paid aux unique within tight a (List.mem_filter.mpr ⟨member,cut⟩))
  have detours (d : Detour p) : w (.first d)=false ∧ w (.last d)=false := by
    obtain ⟨first,last⟩ := detour_members p d
    constructor
    · apply Bool.eq_false_iff.mpr
      intro cut
      obtain ⟨_,_,impossible⟩ := paid_only _ first cut
      cases impossible
    · apply Bool.eq_false_iff.mpr
      intro cut
      obtain ⟨_,_,impossible⟩ := paid_only _ last cut
      cases impossible
  refine ⟨spent,extra,?_,detours,?_⟩
  · intro i present
    have bad := missed_member p core i present
    have cls := missed_edge_unprotected p.edges owner blocks possible core aux.length charge budget _ bad
    have thin : p.width i=1 := by
      apply Decidable.byContradiction
      intro thick
      have fit : 0<p.width i-1 := by
        have low := positive i
        omega
      let side := chargedSide p w i
      let d : Detour p := ⟨side,⟨0,fit⟩⟩
      have ends := (missed_iff p core i).mp present
      have blocked := charged_side_blocked p w i valid.1 ends.1 ends.2
      have cut := choice_deleted p w side blocked d.2
      have kept := detours d
      change w (cutPath w d)=true at cut
      simp [cutPath,kept.1,kept.2] at cut
    cases h : marked i
    · exact (cls.2 (protects i h thin cls.1)).elim
    · rfl
  · intro side
    constructor
    · intro cut
      obtain ⟨i,bad,eq⟩ := paid_only _ (direct_member p side) cut
      have same := Arc.direct.inj eq
      have id : i=side.1 := congrArg Prod.fst same
      subst i
      exact ⟨bad,same.symm⟩
    · rintro ⟨bad,choice⟩
      have paid := (List.mem_filter.mp (charged_direct_deleted p w valid.1 side.1 bad)).2
      exact choice.symm ▸ paid

end NPFormal.DeletionPortInventory
