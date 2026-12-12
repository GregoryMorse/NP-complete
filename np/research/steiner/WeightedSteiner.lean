import ForestAccounting
import NPFormal.BinaryWidths
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.WeightedSteiner
open WalkComponents (Connected)
open OrderedEdgeConnectivity (Edge adjacent)
open FiniteRegions (card indicator mass)

structure Instance where
  n : Nat
  edges : List (Edge n)
  forward : ∀ e∈edges,e.1.val<e.2.val
  simple : edges.Nodup
  terminal : Fin n → Bool
  weight : Fin edges.length → Nat
  budget : Nat
  weightBits : Nat
  budgetBits : Nat
  weightPositive : 0<weightBits
  budgetPositive : 0<budgetBits
  weightsFit : ∀ i,weight i<2^weightBits
  budgetFits : budget<2^budgetBits

abbrev Bits (p : Instance) := Fin p.edges.length → Bool

def selected (p : Instance) (bits : Bits p) : List (Edge p.n) :=
  ((List.finRange p.edges.length).filter bits).map p.edges.get

def active (p : Instance) (bits : Bits p) (u : Fin p.n) : Bool :=
  p.terminal u || (selected p bits).any (fun e => e.1==u || e.2==u)

def activeCount (p : Instance) (bits : Bits p) : Nat := card (List.finRange p.n) (active p bits)

def someActive (p : Instance) (bits : Bits p) : Bool := (List.finRange p.n).any (active p bits)

def connected (p : Instance) (bits : Bits p) : Prop :=
  ∀ u v,active p bits u=true → active p bits v=true → Connected (adjacent (selected p bits)) u v

def cost (p : Instance) (bits : Bits p) : Nat :=
  mass ((List.finRange p.edges.length).filter bits) p.weight

def seed (p : Instance) : OrderedEdgeConnectivity.Labels p.n := OrderedEdgeConnectivity.initial p.n

def accepts (p : Instance) (bits : Bits p) : Prop :=
  (connected p bits ∧ ForestAccounting.hasNoClosingEdge [] (selected p bits)) ∧ cost p bits≤p.budget

def problem : Problem where
  Instance := Instance
  Witness p := Bits p
  valid := accepts

theorem selected_ends (p : Instance) (bits : Bits p) (e : Edge p.n) (member : e∈selected p bits) :
    active p bits e.1=true ∧ active p bits e.2=true := by
  constructor
  · exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨e,member,by simp⟩))
  · exact Bool.or_eq_true_iff.mpr (Or.inr (List.any_eq_true.mpr ⟨e,member,by simp⟩))

theorem selected_subset (p : Instance) (bits : Bits p) : selected p bits⊆p.edges := by
  intro e member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  exact List.get_mem p.edges i

theorem selected_count (p : Instance) (bits : Bits p) :
    (selected p bits).length=card (List.finRange p.edges.length) bits := by
  simp [selected,card]

theorem shape (p : Instance) (bits : Bits p) :
    accepts p bits ↔
      connected p bits ∧ (selected p bits).length+indicator (someActive p bits)=activeCount p bits ∧
      cost p bits≤p.budget := by
  have tree : (connected p bits ∧ ForestAccounting.hasNoClosingEdge [] (selected p bits)) ↔
      connected p bits ∧ (selected p bits).length+indicator (someActive p bits)=activeCount p bits :=
    ForestAccounting.tree_census (active p bits) (selected p bits) (selected_ends p bits)
  unfold accepts
  rw [tree]
  exact and_assoc

def terminalsConnected (p : Instance) : Prop :=
  ∀ u v,p.terminal u=true → p.terminal v=true → Connected (adjacent p.edges) u v

theorem terminal_connected (p : Instance) (bits : Bits p) (good : accepts p bits) : terminalsConnected p := by
  have lift {u v : Fin p.n} (trace : Connected (adjacent (selected p bits)) u v) :
      Connected (adjacent p.edges) u v := by
    induction trace with
    | self _ => exact .self _
    | edge h =>
      apply Connected.edge
      change (p.edges.contains _ || p.edges.contains _)=true
      have member e (on : (selected p bits).contains e=true) : p.edges.contains e=true :=
        List.contains_iff_mem.mpr (selected_subset p bits (List.contains_iff_mem.mp on))
      rcases Bool.or_eq_true_iff.mp h with yes | yes
      · exact Bool.or_eq_true_iff.mpr (Or.inl (member _ yes))
      · exact Bool.or_eq_true_iff.mpr (Or.inr (member _ yes))
    | join _ _ first last => exact .join first last
  intro u v start finish
  exact lift (good.1.1 u v (Bool.or_eq_true_iff.mpr (Or.inl start)) (Bool.or_eq_true_iff.mpr (Or.inl finish)))

def terminalCheck (p : Instance) : Bool :=
  let labels := p.edges.foldl OrderedEdgeConnectivity.connect (seed p)
  ((List.finRange p.n).filter p.terminal).all (fun u =>
    ((List.finRange p.n).filter p.terminal).all (fun v => labels u==labels v))

theorem terminalCheck_valid (p : Instance) : terminalCheck p=true ↔ terminalsConnected p := by
  simp only [terminalCheck,List.all_eq_true,List.mem_filter,List.mem_finRange,true_and,beq_iff_eq,
    OrderedEdgeConnectivity.labels_correct,seed,terminalsConnected]
  exact ⟨fun h u v a b => h u a v b,fun h u a v b => h u v a b⟩

theorem allEdgesLimit (p : Instance) (bits : Bits p) :
    cost p bits≤mass (List.finRange p.edges.length) p.weight := by
  have bound (ls : List (Fin p.edges.length)) : mass (ls.filter bits) p.weight≤mass ls p.weight := by
    induction ls with
    | nil => exact Nat.le_refl _
    | cons a rest ih =>
      cases h : bits a <;> simp [mass,h] at ih ⊢ <;> omega
  exact bound _

end NPFormal.WeightedSteiner
