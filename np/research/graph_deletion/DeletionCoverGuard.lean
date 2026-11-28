import DeletionCliqueAdapters
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCoverGuard
open TightCoverBudget DeletionCliqueBudget
open DeletionFan (Fan missedEdges missed_edges_length)
open DeletionCliqueAdapters (Partition edgeCheck edge_check_iff weighted_core)

inductive Guard {n : Nat} (p : Fan n) (budget : Nat) : Prop where
  | expensive (width : ∀ i,budget<p.width i)
  | impossible {q : Nat} (owner : Fin n → Fin q) (blocks : cliques p.edges owner)
      (positive : ∀ i,1≤p.width i) (floor : budget<n-q)
  | tight {q : Nat} (partition : Partition p q) (exact : budget=n-q)

def cliqueCheck {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) : Bool :=
  ((List.finRange n).all fun u => (List.finRange n).all fun v =>
    decide (u≠v → owner u=owner v → adjacent p.edges u v))

theorem clique_check_iff {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) :
    cliqueCheck p owner=true ↔ cliques p.edges owner := by
  simp only [cliqueCheck,cliques,List.all_eq_true,List.mem_finRange,forall_const,decide_eq_true_eq]

/-- The graph parser can bypass clique discovery when every obstruction
    already costs more than the budget. Otherwise check its supplied cliques. -/
def check {n q : Nat} (p : Fan n) (budget : Nat) (owner : Option (Fin n → Fin q)) : Bool :=
  let edges := List.finRange p.edges.length
  (edges.all (fun i => decide (1≤p.width i))) &&
    ((edges.all (fun i => decide (budget<p.width i))) ||
      match owner with
      | none => false
      | some block => decide (q≤n) && cliqueCheck p block &&
          (decide (budget<n-q) || (decide (budget=n-q) && edges.all (edgeCheck p block))))

theorem check_sound {n q : Nat} (p : Fan n) (budget : Nat) (owner : Option (Fin n → Fin q))
    (accepted : check p budget owner=true) : Guard p budget := by
  have both := (Bool.and_eq_true _ _).mp accepted
  have pos : ∀ i,1≤p.width i := fun i => of_decide_eq_true
    (List.all_eq_true.mp both.1 _ (List.mem_finRange i))
  rcases (Bool.or_eq_true_iff.mp both.2) with enough | other
  · exact .expensive (fun i => of_decide_eq_true (List.all_eq_true.mp enough _ (List.mem_finRange i)))
  · cases owner with
    | none => contradiction
    | some block =>
      have h := (Bool.and_eq_true _ _).mp other
      have shape := (Bool.and_eq_true _ _).mp h.1
      have fits : q≤n := of_decide_eq_true shape.1
      have cl := (clique_check_iff p block).mp shape.2
      rcases (Bool.or_eq_true_iff.mp h.2) with low | tight
      · exact .impossible block cl pos (of_decide_eq_true low)
      · obtain ⟨eq,guards⟩ := (Bool.and_eq_true _ _).mp tight
        exact .tight ⟨block,fits,cl,pos,fun i => (edge_check_iff p block i).mp
          (List.all_eq_true.mp guards _ (List.mem_finRange i))⟩ (of_decide_eq_true eq)

theorem covered_from_charge {n : Nat} (p : Fan n) (budget : Nat) (guard : Guard p budget)
    (word : Fin n → Bool) (aux : Nat)
    (weighted : ((missedEdges p word).map p.width).sum≤aux) (cost : selectedCount word+aux≤budget) :
    covers p.edges word := by
  cases guard with
  | expensive widths =>
    let missed := missedEdges p word
    have charge : (budget+1)*missed.length≤aux := Nat.le_trans
      (minimum_payment_sum missed p.width (budget+1) (fun i _ => Nat.succ_le_of_lt (widths i))) weighted
    apply covers_of_no_defects
    rw [← missed_edges_length]
    apply Nat.eq_zero_of_not_pos
    intro nonzero
    have extra := Nat.mul_le_mul_left (budget+1) (Nat.succ_le_of_lt nonzero)
    simp only [Nat.mul_one] at extra
    change (budget+1)*missed.length≤aux at charge
    exact Nat.not_succ_le_self budget (Nat.le_trans extra (Nat.le_trans charge (by omega)))
  | impossible owner blocks positive floor =>
    let missed := missedEdges p word
    have once := minimum_payment_sum missed p.width 1 (fun i _ => positive i)
    simp only [Nat.one_mul] at once
    have missing := missed_edges_length p word
    have upper := repair_size p.edges word
    have lower := cover_floor p.edges owner blocks _ (repair_covers p.edges word)
    change missed.length=(uncovered p.edges word).length at missing
    change (missed.map p.width).sum≤aux at weighted
    exact False.elim (by omega)
  | tight partition exactBudget =>
    have exact := weighted_core p partition word aux weighted (exactBudget ▸ cost)
    exact exact.1.1

theorem accepted_iff {n : Nat} (p : Fan n) (budget : Nat) (guard : Guard p budget)
    (word : Fin n → Bool) (aux : Nat) (graphOK : Prop)
    (charge : graphOK → ((missedEdges p word).map p.width).sum≤aux)
    (sufficient : covers p.edges word → graphOK) :
    (graphOK ∧ selectedCount word+aux≤budget) ↔ (covers p.edges word ∧ selectedCount word+aux≤budget) :=
  ⟨fun h => ⟨covered_from_charge p budget guard word aux (charge h.1) h.2,h.2⟩,
    fun h => ⟨sufficient h.1,h.2⟩⟩

theorem fan_accepted_iff {n : Nat} (p : Fan n) (budget : Nat) (guard : Guard p budget)
    (mode : DeletionFan.Mode) (w : DeletionFan.Vertex p → Bool) :
    DeletionFan.accepts p mode budget w ↔
      covers p.edges (DeletionFan.coreMask w) ∧
        selectedCount (DeletionFan.coreMask w)+(DeletionFan.deletedAux p w).length≤budget :=
  accepted_iff p budget guard _ _ _ (DeletionFan.weighted_charges p mode w) (DeletionFan.cover_accepts_graph p mode w)

theorem ports_accepted_iff {n : Nat} (p : Fan n) (budget : Nat) (guard : Guard p budget)
    (positive : ∀ i,1≤p.width i) (w : DeletionPorts.Arc p → Bool) :
    DeletionPorts.accepts p budget w ↔
      covers p.edges (DeletionPorts.coreMask w) ∧
        selectedCount (DeletionPorts.coreMask w)+(DeletionPorts.deletedAux p w).length≤budget :=
  accepted_iff p budget guard _ _ _ (fun acyclic => DeletionPorts.weighted_charges p w acyclic positive)
    (DeletionPorts.cover_DAG p w)

end NPFormal.DeletionCoverGuard
