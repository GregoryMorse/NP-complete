import DeletionCliqueBudget
import DeletionPorts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionCliqueAdapters
open TightCoverBudget DeletionCliqueBudget
open DeletionFan (Fan edge missedEdges missed_edges_length)

/-- Every one-copy edge within a block is protected. Edges between blocks
    need only one copy, regardless of their endpoints. -/
structure Partition {n : Nat} (p : Fan n) (q : Nat) where
  owner : Fin n → Fin q
  fits : q≤n
  complete : cliques p.edges owner
  positive : ∀ i,1≤p.width i
  guard : ∀ i,p.width i=1 → owner (edge p i).1=owner (edge p i).2 →
    protectedEdge p.edges owner (edge p i)

def guardCheck {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) (e : Fin n × Fin n) : Bool :=
  (List.finRange q).any (fun block =>
    decide (block≠owner e.1) && (List.finRange n).all (fun v =>
      decide (owner v=block → adjacent p.edges e.1 v ∨ adjacent p.edges e.2 v)))

theorem guard_check_iff {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) (e : Fin n × Fin n) :
    guardCheck p owner e=true ↔ protectedEdge p.edges owner e := by
  simp only [guardCheck,protectedEdge,List.any_eq_true,List.all_eq_true,List.mem_finRange,
    true_and,forall_const,Bool.and_eq_true,decide_eq_true_eq]

def edgeCheck {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) (i : Fin p.edges.length) : Bool :=
  if p.width i=1 ∧ owner (edge p i).1=owner (edge p i).2 then guardCheck p owner (edge p i)
  else true

theorem edge_check_iff {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) (i : Fin p.edges.length) :
    edgeCheck p owner i=true ↔
      (p.width i=1 → owner (edge p i).1=owner (edge p i).2 → protectedEdge p.edges owner (edge p i)) := by
  unfold edgeCheck
  by_cases question : p.width i=1 ∧ owner (edge p i).1=owner (edge p i).2
  · rw [ite_eq_left question,guard_check_iff]
    exact ⟨fun h _ _ => h,fun h => h question.1 question.2⟩
  · rw [ite_eq_right question]
    exact ⟨fun _ one same => (question ⟨one,same⟩).elim,fun _ => rfl⟩

def partitionCheck {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) : Bool :=
  decide (q≤n) &&
    ((List.finRange n).all fun u => (List.finRange n).all fun v =>
      decide (u≠v → owner u=owner v → adjacent p.edges u v)) &&
    ((List.finRange p.edges.length).all fun i => decide (1≤p.width i) && edgeCheck p owner i)

theorem partition_check_iff {n q : Nat} (p : Fan n) (owner : Fin n → Fin q) :
    partitionCheck p owner=true ↔ q≤n ∧ cliques p.edges owner ∧
      (∀ i,1≤p.width i) ∧
      (∀ i,p.width i=1 → owner (edge p i).1=owner (edge p i).2 →
        protectedEdge p.edges owner (edge p i)) := by
  simp only [partitionCheck,cliques,List.all_eq_true,List.mem_finRange,forall_const,Bool.and_eq_true,
    decide_eq_true_eq,edge_check_iff,forall_and, and_assoc]

def checkedPartition {n q : Nat} (p : Fan n) (owner : Fin n → Fin q)
    (valid : partitionCheck p owner=true) : Partition p q :=
  let facts := (partition_check_iff p owner).mp valid
  ⟨owner,facts.1,facts.2.1,facts.2.2.1,facts.2.2.2⟩

def Core {n q : Nat} (p : Fan n) (mask : Fin n → Bool) : Prop :=
  covers p.edges mask ∧ selectedCount mask=n-q

def coreCheck {n q : Nat} (p : Fan n) (mask : Fin n → Bool) : Bool :=
  (p.edges.all fun e => mask e.1 || mask e.2) && decide (selectedCount mask=n-q)

theorem core_check_iff {n q : Nat} (p : Fan n) (mask : Fin n → Bool) :
    coreCheck (q:=q) p mask=true ↔ Core (q:=q) p mask := by
  simp only [coreCheck,Core,covers,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]

theorem weighted_core {n q : Nat} (p : Fan n) (d : Partition p q) (mask : Fin n → Bool) (aux : Nat)
    (charge : ((missedEdges p mask).map p.width).sum≤aux)
    (spend : selectedCount mask+aux≤n-q) : Core (q:=q) p mask ∧ aux=0 := by
  let missed := missedEdges p mask
  have necessary := minimum_payment_sum missed p.width 1 (fun i _ => d.positive i)
  simp only [Nat.one_mul] at necessary
  have count : missed.length=(uncovered p.edges mask).length := missed_edges_length p mask
  have once : (uncovered p.edges mask).length≤aux := by
    change (missed.map p.width).sum≤aux at charge
    omega
  have lower := cover_floor p.edges d.owner d.complete _ (repair_covers p.edges mask)
  have cost := repair_size p.edges mask
  have tight : (missed.map p.width).sum≤missed.length := by
    change (missed.map p.width).sum≤aux at charge
    omega
  have single := single_payments_at_equality missed p.width (fun i _ => d.positive i) tight
  obtain ⟨good,spent,empty⟩ := exact_core_protected p.edges d.owner d.complete d.fits mask aux once spend (by
    intro e bad same
    have ⟨member,left,right⟩ := (uncovered_membership p.edges mask e).mp bad
    obtain ⟨i,range,eq⟩ := List.mem_iff_getElem.mp member
    let id : Fin p.edges.length := ⟨i,range⟩
    have equal : edge p id=e := eq
    have found : id∈missed := List.mem_filter.mpr ⟨List.mem_finRange _,by simp [equal,left,right]⟩
    exact equal ▸ d.guard id (single id found) (equal.symm ▸ same))
  exact ⟨⟨good,spent⟩,empty⟩

theorem fan_exact {n q : Nat} (p : Fan n) (d : Partition p q) (mode : DeletionFan.Mode)
    (w : DeletionFan.Vertex p → Bool) :
    DeletionFan.accepts p mode (n-q) w ↔
      Core (q:=q) p (DeletionFan.coreMask w) ∧ w=DeletionFan.extend (DeletionFan.coreMask w) := by
  constructor
  · intro ⟨valid,within⟩
    have tight := weighted_core p d _ _ (DeletionFan.weighted_charges p mode w valid) within
    exact ⟨tight.1,(DeletionFan.extend_restrict p w tight.2).symm⟩
  · intro ⟨⟨cover,spent⟩,same⟩
    exact same ▸ DeletionFan.extend_cover p mode _ (DeletionFan.coreMask w) cover (Nat.le_of_eq spent)

theorem port_exact {n q : Nat} (p : Fan n) (d : Partition p q)
    (w : DeletionPorts.Arc p → Bool) :
    DeletionPorts.accepts p (n-q) w ↔
      Core (q:=q) p (DeletionPorts.coreMask w) ∧ w=DeletionPorts.extend (DeletionPorts.coreMask w) := by
  constructor
  · intro ⟨valid,within⟩
    have tight := weighted_core p d _ _ (DeletionPorts.weighted_charges p w valid d.positive) within
    exact ⟨tight.1,(DeletionPorts.extend_restrict p w tight.2).symm⟩
  · intro ⟨⟨cover,spent⟩,same⟩
    exact same ▸ DeletionPorts.extend_cover p _ (DeletionPorts.coreMask w) cover (Nat.le_of_eq spent)

def codec {S T : Type} (source : S → Prop) (target : T → Prop)
    (extend : S → T) (restrict : T → S)
    (inverse : ∀ x,restrict (extend x)=x)
    (valid : ∀ w,target w ↔ source (restrict w) ∧ w=extend (restrict w)) :
    WitnessEquiv {x // source x} {w // target w} where
  encode x := ⟨extend x.val,(valid _).mpr (by simp only [inverse,x.property,and_self])⟩
  decode w := ⟨restrict w.val,((valid _).mp w.property).1⟩
  decode_encode x := Subtype.ext (inverse x.val)
  encode_decode w := Subtype.ext (((valid _).mp w.property).2.symm)

def fanWitnesses {n q : Nat} (p : Fan n) (d : Partition p q) (mode : DeletionFan.Mode) :
    WitnessEquiv {x // Core (q:=q) p x} {w // DeletionFan.accepts p mode (n-q) w} :=
  codec _ _ DeletionFan.extend DeletionFan.coreMask DeletionFan.core_restrict (fan_exact p d mode)

def portWitnesses {n q : Nat} (p : Fan n) (d : Partition p q) :
    WitnessEquiv {x // Core (q:=q) p x} {w // DeletionPorts.accepts p (n-q) w} :=
  codec _ _ DeletionPorts.extend DeletionPorts.coreMask DeletionPorts.core_restrict (port_exact p d)

def doubled {n : Nat} (p : Fan n) : Nat :=
  ((List.finRange p.edges.length).filter (fun i => decide (p.width i=2))).length

theorem mixed_sizes {n : Nat} (p : Fan n) (small : ∀ i,p.width i=1 ∨ p.width i=2) :
    (DeletionFan.emittedVertices p).length=n+p.edges.length+doubled p ∧
    (DeletionFan.emittedEdges p).length=3*p.edges.length+2*doubled p ∧
    (DeletionPorts.emittedVertices p).length=2*n+2*doubled p ∧
    (DeletionPorts.emittedEdges p).length=n+2*p.edges.length+4*doubled p := by
  have count (xs : List (Fin p.edges.length)) :
      (xs.map p.width).sum=xs.length+(xs.filter (fun i => decide (p.width i=2))).length ∧
      (xs.map (fun i => p.width i-1)).sum=(xs.filter (fun i => decide (p.width i=2))).length := by
    induction xs with
    | nil => simp
    | cons a tail ih =>
      obtain ⟨widths,detours⟩ := ih
      rcases small a with one | two
      · simp [List.filter_cons,one,widths,detours] <;> omega
      · simp [List.filter_cons,two,widths,detours] <;> omega
  have ⟨widths,detours⟩ := count (List.finRange p.edges.length)
  rw [List.length_finRange] at widths
  have fan := DeletionFan.emitted_sizes p
  have ports := DeletionPorts.emitted_sizes p
  unfold DeletionPorts.detourSum at ports
  unfold doubled
  omega

end NPFormal.DeletionCliqueAdapters
