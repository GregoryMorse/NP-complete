import TightCoverBudget
import NPFormal.GraphSubset.BlockTransversals
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCliqueBudget
open TightCoverBudget

def adjacent {n : Nat} (edges : Edges n) (u v : Fin n) : Prop :=
  (u,v)∈edges ∨ (v,u)∈edges

instance {n : Nat} (edges : Edges n) (u v : Fin n) : Decidable (adjacent edges u v) := by
  unfold adjacent
  infer_instance

def cliques {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) : Prop :=
  ∀ u v,u≠v → owner u=owner v → adjacent edges u v

def meets {n : Nat} (u : Fin n) (e : Fin n × Fin n) : Bool :=
  decide (u=e.1 ∨ u=e.2)

def incidentRepair {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (u : Fin n) : Fin n → Bool :=
  augment mask (u :: ((uncovered edges mask).filter (fun e => !(meets u e))).map Prod.fst)

theorem incident_repair {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (u : Fin n) :
    covers edges (incidentRepair edges mask u) ∧
    selectedCount (incidentRepair edges mask u)+((uncovered edges mask).filter (meets u)).length≤
      selectedCount mask+(uncovered edges mask).length+1 := by
  let rest := (uncovered edges mask).filter (fun e => !(meets u e))
  constructor
  · apply augment_covers
    intro e missed
    cases met : meets u e with
    | false =>
      have remaining : e∈rest := List.mem_filter.mpr ⟨missed, by simp [met]⟩
      exact Or.inl (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨e,remaining,rfl⟩))
    | true =>
      rcases of_decide_eq_true met with first | last
      · exact Or.inl (by simp [first])
      · exact Or.inr (by simp [last])
  · have amount := augment_size mask (u :: rest.map Prod.fst)
    have total := List.length_eq_countP_add_countP (meets u) (l:=uncovered edges mask)
    simp only [List.countP_eq_length_filter] at total
    have complement : (fun e => decide (¬meets u e=true))=(fun e => !(meets u e)) := by
      funext e
      cases meets u e <;> rfl
    rw [complement] at total
    change selectedCount (incidentRepair edges mask u)≤selectedCount mask+(u::rest.map Prod.fst).length at amount
    simp only [List.length_cons,List.length_map,rest] at amount
    omega

theorem incident_repair_before {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (u v : Fin n)
    (kept : incidentRepair edges mask u v=false) : mask v=false := by
  by_cases h : mask v=true
  · have deleted : incidentRepair edges mask u v=true := (augment_selected mask _ v).mpr (Or.inl h)
    simp [kept] at deleted
  · exact Bool.eq_false_iff.mpr h

theorem incident_repair_removes {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (u : Fin n) :
    incidentRepair edges mask u u=true :=
  (augment_selected mask _ u).mpr (Or.inr (by simp))

theorem uncovered_membership {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (e : Fin n × Fin n) :
    e∈uncovered edges mask ↔ e∈edges ∧ mask e.1=false ∧ mask e.2=false := by
  simp [uncovered]

theorem missed_matching {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (k aux : Nat)
    (floor : ∀ w,covers edges w → k≤selectedCount w)
    (once : (uncovered edges mask).length≤aux) (spend : selectedCount mask+aux≤k)
    {e f : Fin n × Fin n} (he : e∈uncovered edges mask) (hf : f∈uncovered edges mask)
    (distinct : e≠f) (u : Fin n) (ue : meets u e=true) (uf : meets u f=true) : False := by
  have atLeast : 2≤((uncovered edges mask).filter (meets u)).length :=
    (show [e,f].Nodup by simp [distinct]).length_le_of_subset (by
      intro x listed
      simp only [List.mem_cons,List.not_mem_nil,or_false] at listed
      rcases listed with rfl | rfl
      · exact List.mem_filter.mpr ⟨he,ue⟩
      · exact List.mem_filter.mpr ⟨hf,uf⟩)
  have repair := incident_repair edges mask u
  have need := floor _ repair.1
  omega

theorem cover_unique {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (blocks : cliques edges owner) (mask : Fin n → Bool) (cover : covers edges mask) :
    BlockTransversals.unique owner (VertexSubsets.negate mask) := by
  intro u v hu hv same
  by_cases eq : u=v
  · exact eq
  · change (!(mask u))=true at hu
    change (!(mask v))=true at hv
    have uFalse : mask u=false := by simpa using hu
    have vFalse : mask v=false := by simpa using hv
    rcases blocks u v eq same with edge | edge
    · have bad := cover (u,v) edge
      simp [uFalse,vFalse] at bad
    · have bad := cover (v,u) edge
      simp [uFalse,vFalse] at bad

theorem cover_floor {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (blocks : cliques edges owner) (mask : Fin n → Bool) (cover : covers edges mask) :
    n-q≤selectedCount mask := by
  have unique := BlockTransversals.image_nodup owner _ (cover_unique edges owner blocks mask cover)
  have bound := unique.length_le_of_subset (l₂:=List.finRange q) (fun a _ => List.mem_finRange a)
  simp only [List.length_map,BlockTransversals.chosen_count,List.length_finRange] at bound
  have total : VertexSubsets.card (VertexSubsets.negate mask)+selectedCount mask=n :=
    VertexSubsets.complement_card mask
  omega

theorem tight_cover_fills {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (blocks : cliques edges owner) (mask : Fin n → Bool) (cover : covers edges mask)
    (possible : q≤n) (within : selectedCount mask≤n-q) (i : Fin q) :
    ∃ a,mask a=false ∧ owner a=i := by
  have total : VertexSubsets.card (VertexSubsets.negate mask)+selectedCount mask=n :=
    VertexSubsets.complement_card mask
  let selected : BlockTransversals.selections owner :=
    ⟨VertexSubsets.negate mask,by omega,cover_unique edges owner blocks mask cover⟩
  obtain ⟨a,kept,block⟩ := BlockTransversals.filled owner selected i
  change (!(mask a))=true at kept
  exact ⟨a,by simpa using kept,block⟩

/-- Either endpoint meets every vertex of a separate clique block. -/
def protectedEdge {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q) (e : Fin n × Fin n) : Prop :=
  ∃ block,block≠owner e.1 ∧ ∀ v,owner v=block → adjacent edges e.1 v ∨ adjacent edges e.2 v

theorem missed_edge_unprotected {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (blocks : cliques edges owner) (possible : q≤n) (mask : Fin n → Bool) (aux : Nat)
    (once : (uncovered edges mask).length≤aux) (spend : selectedCount mask+aux≤n-q)
    (e : Fin n × Fin n) (missed : e∈uncovered edges mask) :
    owner e.1=owner e.2 ∧ ¬protectedEdge edges owner e := by
  let missing := uncovered edges mask
  have floor := cover_floor edges owner blocks
  have noNeighbor (e : Fin n × Fin n) (missed : e∈missing) (u v : Fin n)
      (meetsU : meets u e=true) (outsideLeft : v≠e.1) (outsideRight : v≠e.2)
      (kept : mask v=false) : ¬adjacent edges u v := by
    have endpoints := (uncovered_membership edges mask e).mp missed
    have keptU : mask u=false := by
      rcases of_decide_eq_true meetsU with first | second
      · exact first ▸ endpoints.2.1
      · exact second ▸ endpoints.2.2
    intro edge
    rcases edge with direct | reverse
    · have another : (u,v)∈missing := (uncovered_membership edges mask _).mpr ⟨direct,keptU,kept⟩
      exact missed_matching edges mask _ _ floor once spend missed another
        (fun eq => outsideRight ((congrArg Prod.snd eq).symm)) u meetsU (by simp [meets])
    · have another : (v,u)∈missing := (uncovered_membership edges mask _).mpr ⟨reverse,kept,keptU⟩
      exact missed_matching edges mask _ _ floor once spend missed another
        (fun eq => outsideLeft ((congrArg Prod.fst eq).symm)) u meetsU (by simp [meets])
  have same : owner e.1=owner e.2 := by
    apply Decidable.byContradiction
    intro different
    have incident := incident_repair edges mask e.1
    have includes : e∈missing.filter (meets e.1) :=
      List.mem_filter.mpr ⟨missed, by simp [meets]⟩
    have paid := List.length_pos_of_mem includes
    change 0<((uncovered edges mask).filter (meets e.1)).length at paid
    have fits : selectedCount (incidentRepair edges mask e.1)≤n-q := by omega
    obtain ⟨v,kept,block⟩ :=
      tight_cover_fills edges owner blocks _ incident.1 possible fits (owner e.1)
    have before := incident_repair_before edges mask e.1 v kept
    have distinctLeft : v≠e.1 := by
      intro eq
      subst v
      rw [incident_repair_removes] at kept
      contradiction
    have distinctRight : v≠e.2 := fun eq => different (eq ▸ block.symm)
    exact noNeighbor e missed e.1 v (by simp [meets]) distinctLeft distinctRight before
      (blocks e.1 v distinctLeft.symm block.symm)
  refine ⟨same,?_⟩
  rintro ⟨block,other,neighbors⟩
  have fits : selectedCount (repair edges mask)≤n-q := by
    have bound := repair_size edges mask
    omega
  obtain ⟨v,kept,member⟩ :=
    tight_cover_fills edges owner blocks _ (repair_covers edges mask) possible fits block
  have before : mask v=false := Bool.eq_false_iff.mpr (fun h => by
    have deleted := repair_keeps edges mask v h
    simp [kept] at deleted)
  have left : v≠e.1 := fun eq => other (eq ▸ member.symm)
  have right : v≠e.2 := fun eq => other (same.trans (eq ▸ member)).symm
  rcases neighbors v member with first | second
  · exact noNeighbor e missed e.1 v (by simp [meets]) left right before first
  · exact noNeighbor e missed e.2 v (by simp [meets]) left right before second

theorem exact_core_protected {n q : Nat} (edges : Edges n) (owner : Fin n → Fin q)
    (blocks : cliques edges owner) (possible : q≤n) (mask : Fin n → Bool) (aux : Nat)
    (once : (uncovered edges mask).length≤aux) (spend : selectedCount mask+aux≤n-q)
    (guard : ∀ e∈uncovered edges mask,owner e.1=owner e.2 → protectedEdge edges owner e) :
    covers edges mask ∧ selectedCount mask=n-q ∧ aux=0 := by
  have none : (uncovered edges mask).length=0 := by
    apply Nat.eq_zero_of_not_pos
    intro positive
    obtain ⟨e,missed⟩ := List.length_pos_iff_exists_mem.mp positive
    have classified := missed_edge_unprotected edges owner blocks possible mask aux once spend e missed
    exact classified.2 (guard e missed classified.1)
  have good := covers_of_no_defects edges mask none
  have lower := cover_floor edges owner blocks mask good
  exact ⟨good,by omega,by omega⟩

end NPFormal.DeletionCliqueBudget
