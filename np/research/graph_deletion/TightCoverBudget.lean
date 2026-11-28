import Init
import Init.Data.List.Perm
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.TightCoverBudget

abbrev Edges (n : Nat) := List (Fin n × Fin n)

def selectedCount {n : Nat} (mask : Fin n → Bool) : Nat := ((List.finRange n).filter mask).length

def covers {n : Nat} (edges : Edges n) (mask : Fin n → Bool) : Prop :=
  ∀ e∈edges,(mask e.1 || mask e.2)=true

def uncovered {n : Nat} (edges : Edges n) (mask : Fin n → Bool) : Edges n :=
  edges.filter (fun e => !(mask e.1 || mask e.2))

def augment {n : Nat} (mask : Fin n → Bool) (extra : List (Fin n)) (v : Fin n) : Bool :=
  decide (v∈(List.finRange n).filter mask ++ extra)

def repair {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (v : Fin n) : Bool :=
  augment mask ((uncovered edges mask).map Prod.fst) v

theorem augment_selected {n : Nat} (mask : Fin n → Bool) (extra : List (Fin n)) (v : Fin n) :
    augment mask extra v=true ↔ mask v=true ∨ v∈extra := by
  simp [augment]

theorem repair_keeps {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (v : Fin n)
    (kept : mask v=true) : repair edges mask v=true := by
  exact (augment_selected mask _ v).mpr (Or.inl kept)

theorem augment_covers {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (extra : List (Fin n))
    (hits : ∀ e∈uncovered edges mask,e.1∈extra ∨ e.2∈extra) :
    covers edges (augment mask extra) := by
  intro e member
  apply Bool.or_eq_true_iff.mpr
  simp only [augment_selected]
  by_cases met : (mask e.1 || mask e.2)=true
  · rcases Bool.or_eq_true_iff.mp met with first | last
    · exact Or.inl (Or.inl first)
    · exact Or.inr (Or.inl last)
  · have missed : e∈uncovered edges mask := List.mem_filter.mpr ⟨member,by simpa using met⟩
    exact (hits e missed).imp Or.inr Or.inr

theorem repair_covers {n : Nat} (edges : Edges n) (mask : Fin n → Bool) : covers edges (repair edges mask) :=
  augment_covers edges mask _ (fun e missed => Or.inl (List.mem_map.mpr ⟨e,missed,rfl⟩))

theorem augment_size {n : Nat} (mask : Fin n → Bool) (extra : List (Fin n)) :
    selectedCount (augment mask extra)≤selectedCount mask+extra.length := by
  have distinct := (List.nodup_finRange n).filter (augment mask extra)
  have subset : ∀ i∈(List.finRange n).filter (augment mask extra),i∈(List.finRange n).filter mask ++ extra := by
    intro i member
    exact of_decide_eq_true (List.mem_filter.mp member).2
  simpa only [selectedCount,List.length_append]
    using List.Nodup.length_le_of_subset distinct subset

theorem repair_size {n : Nat} (edges : Edges n) (mask : Fin n → Bool) :
    selectedCount (repair edges mask)≤selectedCount mask+(uncovered edges mask).length := by
  have bound := augment_size mask ((uncovered edges mask).map Prod.fst)
  rw [List.length_map] at bound
  exact bound

theorem covers_of_no_defects {n : Nat} (edges : Edges n) (mask : Fin n → Bool)
    (none : (uncovered edges mask).length=0) : covers edges mask := by
  intro e member
  by_cases met : (mask e.1 || mask e.2)=true
  · exact met
  · have missed : e∈uncovered edges mask := List.mem_filter.mpr ⟨member,by simpa using met⟩
    have positive := List.length_pos_of_mem missed
    omega

theorem minimum_payment_sum {A : Type} (items : List A) (weight : A → Nat) (quota : Nat)
    (each : ∀ a∈items,quota≤weight a) : quota*items.length≤(items.map weight).sum := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    have first := each a (by simp)
    have tail := ih (fun b member => each b (by simp [member]))
    simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_succ]
    omega

theorem single_payments_at_equality {A : Type} (items : List A) (weight : A → Nat)
    (positive : ∀ a∈items,1≤weight a) (tight : (items.map weight).sum≤items.length) :
    ∀ a∈items,weight a=1 := by
  induction items with
  | nil => simp
  | cons a rest ih =>
    have first := positive a (by simp)
    have positiveRest : ∀ b∈rest,1≤weight b := fun b member => positive b (by simp [member])
    have tail := minimum_payment_sum rest weight 1 positiveRest
    simp only [Nat.one_mul] at tail
    simp only [List.map_cons,List.sum_cons,List.length_cons] at tight
    intro b member
    rcases List.mem_cons.mp member with rfl | later
    · omega
    · exact ih positiveRest (by omega) b later

theorem private_charge_sum {Slot : Type} (payments : List (List Slot)) (deleted : List Slot)
    (disjoint : payments.flatten.Nodup)
    (paid : ∀ p∈payments,∀ s∈p,s∈deleted) : (payments.map List.length).sum≤deleted.length := by
  rw [← List.length_flatten]
  apply disjoint.length_le_of_subset
  intro s member
  obtain ⟨p,inPayments,inPayment⟩ := List.mem_flatten.mp member
  exact paid p inPayments s inPayment

/-- Disjoint payments charge the total of their per-obstruction lower bounds. -/
theorem private_charge {Slot : Type} (payments : List (List Slot)) (deleted : List Slot) (quota : Nat)
    (disjoint : payments.flatten.Nodup)
    (paid : ∀ p∈payments,∀ s∈p,s∈deleted)
    (each : ∀ p∈payments,quota≤p.length) : quota*payments.length≤deleted.length :=
  Nat.le_trans (minimum_payment_sum payments List.length quota each)
    (private_charge_sum payments deleted disjoint paid)

/-- A single charged deletion per uncovered edge suffices to repair a
    decision witness within the original budget. -/
theorem decision_repair {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (budget aux : Nat)
    (charge : (uncovered edges mask).length≤aux) (spend : selectedCount mask+aux≤budget) :
    covers edges (repair edges mask) ∧ selectedCount (repair edges mask)≤budget := by
  have size := repair_size edges mask
  exact ⟨repair_covers edges mask,by omega⟩

/-- A tight cover bound and a charge of two on every defect force exact
    core coverage and eliminate all auxiliary deletions. -/
theorem exact_core {n : Nat} (edges : Edges n) (mask : Fin n → Bool) (budget aux : Nat)
    (lower : ∀ w,covers edges w → budget≤selectedCount w)
    (charge : (uncovered edges mask).length≤aux)
    (double : budget=0 ∨ 2*(uncovered edges mask).length≤aux)
    (spend : selectedCount mask+aux≤budget) :
    covers edges mask ∧ selectedCount mask=budget ∧ aux=0 := by
  have floor := lower (repair edges mask) (repair_covers edges mask)
  have size := repair_size edges mask
  have none : (uncovered edges mask).length=0 := by
    rcases double with zero | cost <;> omega
  have valid := covers_of_no_defects edges mask none
  have exactFloor := lower mask valid
  exact ⟨valid,by omega,by omega⟩

def cliquePairs : Nat → Nat
  | 0 => 0
  | t+1 => cliquePairs t+t

theorem clique_pairs_floor (t : Nat) : t≤cliquePairs t+1 := by
  cases t with
  | zero => decide
  | succ t => rw [cliquePairs]; omega

theorem clique_pairs_equality (t : Nat) : cliquePairs t+1=t ↔ t=1 ∨ t=2 := by
  cases t with
  | zero => decide
  | succ t =>
    cases t with
    | zero => decide
    | succ t =>
      cases t with
      | zero => decide
      | succ t =>
        simp only [cliquePairs]
        omega

theorem clique_sum_floor (remaining : List Nat) :
    remaining.sum≤(remaining.map cliquePairs).sum+remaining.length := by
  induction remaining with
  | nil => decide
  | cons head tail ih =>
    have first := clique_pairs_floor head
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- Charging every uncovered clique edge already uses the whole budget.
    Any cross-block charge is impossible. The only tie keeps one or two
    vertices in every block. -/
theorem clique_budget_ties (remaining : List Nat) (extra : Nat)
    (budget : (remaining.map cliquePairs).sum+remaining.length+extra≤remaining.sum) :
    extra=0 ∧ ∀ t∈remaining,t=1 ∨ t=2 := by
  have floor := clique_sum_floor remaining
  have tight : (remaining.map cliquePairs).sum+remaining.length≤remaining.sum := by omega
  refine ⟨by omega,?_⟩
  clear budget floor extra
  induction remaining with
  | nil => simp
  | cons t tail ih =>
    have first := clique_pairs_floor t
    have rest := clique_sum_floor tail
    simp only [List.map_cons,List.sum_cons,List.length_cons] at tight
    have equality : cliquePairs t+1=t := by omega
    have restTight : (tail.map cliquePairs).sum+tail.length≤tail.sum := by omega
    intro x member
    rcases List.mem_cons.mp member with same | inTail
    · simpa only [same] using (clique_pairs_equality t).mp equality
    · exact ih restTight x inTail

/-- The four cuts of an isolated port cycle encode the endpoint choice and
    whether the cut uses its internal or outgoing connector arc. -/
def arcCut (side tagged : Bool) : Fin 4 :=
  ⟨(if tagged then 2 else 0)+(if side then 1 else 0),by cases side <;> cases tagged <;> decide⟩

def arcCutBits (slot : Fin 4) : Bool × Bool :=
  (decide (slot.val%2=1),decide (2≤slot.val))

theorem arc_cut_decode (side tagged : Bool) : arcCutBits (arcCut side tagged)=(side,tagged) := by
  cases side <;> cases tagged <;> decide

theorem arc_cut_encode : ∀ slot : Fin 4,
    arcCut (arcCutBits slot).1 (arcCutBits slot).2=slot := by decide

end NPFormal.TightCoverBudget
