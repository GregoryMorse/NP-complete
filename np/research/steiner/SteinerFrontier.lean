import WeightedSteiner
import BoundedFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.SteinerFrontier
open WeightedSteiner
open OrderedEdgeConnectivity (Edge adjacent)
open WalkComponents (Connected)

def otherEnd {n : Nat} (u : Fin n) (e : Edge n) : Option (Fin n) :=
  if e.1=u then some e.2 else if e.2=u then some e.1 else none

theorem otherEnd_eq {n : Nat} (u v : Fin n) (e : Edge n) :
    otherEnd u e=some v ↔ (e.1=u ∧ e.2=v) ∨ (e.1=v ∧ e.2=u) := by
  by_cases first : e.1=u <;> by_cases last : e.2=u <;>
    simp [otherEnd,first,last] <;> intros <;> simp_all

/-- In the order of the undirected edge tape, exactly as emitted by Python. -/
def neighbors (p : Instance) (u : Fin p.n) : List (Fin p.n × Fin p.edges.length) :=
  (List.finRange p.edges.length).filterMap (fun j =>
    (otherEnd u (p.edges.get j)).map (fun v => (v,j)))

theorem mem_neighbors (p : Instance) (u v : Fin p.n) (i : Fin p.edges.length) :
    (v,i)∈neighbors p u ↔ otherEnd u (p.edges.get i)=some v := by
  rw [neighbors,List.mem_filterMap]
  refine ⟨?_,fun h => ⟨i,List.mem_finRange _,by rw [h]; rfl⟩⟩
  rintro ⟨j,_,key⟩
  cases h : otherEnd u (p.edges.get j) with
  | none => rw [h] at key; cases key
  | some x =>
    rw [h] at key
    have same : x=v ∧ j=i := Prod.mk.inj (Option.some.inj key)
    rw [same.1,same.2] at h
    exact h

theorem selected_adjacency (p : Instance) (bits : Bits p) (u v : Fin p.n) :
    adjacent (selected p bits) u v=true ↔ ∃ j,(v,j)∈neighbors p u ∧ bits j=true := by
  constructor
  · intro h
    have find (a b : Fin p.n) (yes : (a,b)∈selected p bits) :
        ∃ j,p.edges.get j=(a,b) ∧ bits j=true := by
      obtain ⟨j,picked,eq⟩ := List.mem_map.mp yes
      exact ⟨j,eq,(List.mem_filter.mp picked).2⟩
    rcases Bool.or_eq_true_iff.mp h with along | across
    · obtain ⟨j,eq,on⟩ := find u v (List.contains_iff_mem.mp along)
      exact ⟨j,(mem_neighbors p u v j).mpr ((otherEnd_eq _ _ _).mpr
        (Or.inl ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩)),on⟩
    · obtain ⟨j,eq,on⟩ := find v u (List.contains_iff_mem.mp across)
      exact ⟨j,(mem_neighbors p u v j).mpr ((otherEnd_eq _ _ _).mpr
        (Or.inr ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩)),on⟩
  · rintro ⟨j,hit,on⟩
    have chosen : p.edges.get j∈selected p bits :=
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,on⟩,rfl⟩
    rcases (otherEnd_eq _ _ _).mp ((mem_neighbors p u v j).mp hit) with along | across
    · have eq : p.edges.get j=(u,v) := Prod.ext along.1 along.2
      exact Bool.or_eq_true_iff.mpr (Or.inl (List.contains_iff_mem.mpr (eq ▸ chosen)))
    · have eq : p.edges.get j=(v,u) := Prod.ext across.1 across.2
      exact Bool.or_eq_true_iff.mpr (Or.inr (List.contains_iff_mem.mpr (eq ▸ chosen)))

theorem active_neighbors (p : Instance) (bits : Bits p) (u : Fin p.n) :
    active p bits u=(p.terminal u || (neighbors p u).any (fun e => bits e.2)) := by
  apply congrArg (fun b => p.terminal u || b)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨e,member,hit⟩ := List.any_eq_true.mp h
    obtain ⟨j,pick,same⟩ := List.mem_map.mp member
    have on := (List.mem_filter.mp pick).2
    rcases Bool.or_eq_true_iff.mp hit with first | last
    · have one : e.1=u := beq_iff_eq.mp first
      have key : otherEnd u (p.edges.get j)=some e.2 :=
        (otherEnd_eq _ _ _).mpr (Or.inl ⟨(congrArg Prod.fst same).trans one,congrArg Prod.snd same⟩)
      exact List.any_eq_true.mpr ⟨(e.2,j),(mem_neighbors p u e.2 j).mpr key,on⟩
    · have one : e.2=u := beq_iff_eq.mp last
      have key : otherEnd u (p.edges.get j)=some e.1 :=
        (otherEnd_eq _ _ _).mpr (Or.inr ⟨congrArg Prod.fst same,(congrArg Prod.snd same).trans one⟩)
      exact List.any_eq_true.mpr ⟨(e.1,j),(mem_neighbors p u e.1 j).mpr key,on⟩
  · intro h
    obtain ⟨⟨v,j⟩,mem,on⟩ := List.any_eq_true.mp h
    have chosen : p.edges.get j∈selected p bits :=
      List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_finRange _,on⟩,rfl⟩
    refine List.any_eq_true.mpr ⟨_,chosen,?_⟩
    rcases (otherEnd_eq _ _ _).mp ((mem_neighbors p u v j).mp mem) with left | right
    · exact Bool.or_eq_true_iff.mpr (Or.inl (beq_iff_eq.mpr left.1))
    · exact Bool.or_eq_true_iff.mpr (Or.inr (beq_iff_eq.mpr right.2))

theorem selected_loopless (p : Instance) (bits : Bits p) (u : Fin p.n) :
    adjacent (selected p bits) u u=false := by
  cases hit : adjacent (selected p bits) u u
  · rfl
  · obtain ⟨j,mem,_⟩ := (selected_adjacency p bits u u).mp hit
    have order := p.forward _ (List.get_mem p.edges j)
    have endpoints := (otherEnd_eq u u _).mp ((mem_neighbors p u u j).mp mem)
    obtain ⟨a,b⟩ := endpoints.elim id id
    rw [a,b] at order
    exact False.elim (Nat.lt_irrefl _ order)

def root (p : Instance) (bits : Bits p) : Option (Fin p.n) :=
  (List.finRange p.n).find? (active p bits)

def step (p : Instance) (bits : Bits p) (old : Fin p.n → Bool) (u : Fin p.n) : Bool :=
  old u || (neighbors p u).any (fun e => bits e.2 && old e.1)

def rounds (p : Instance) (bits : Bits p) : Nat → Fin p.n → Bool
  | 0 => fun u => root p bits==some u
  | k+1 => step p bits (rounds p bits k)

theorem step_expanded (p : Instance) (bits : Bits p) (old : Fin p.n → Bool) (u : Fin p.n) :
    step p bits old u=(old u || (List.finRange p.n).any (fun v =>
      (u != v) && (adjacent (selected p bits) u v && old v))) := by
  apply congrArg (fun b => old u || b)
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨⟨v,j⟩,mem,values⟩ := List.any_eq_true.mp h
    obtain ⟨on,seen⟩ := Bool.and_eq_true_iff.mp values
    have edge := (selected_adjacency p bits u v).mpr ⟨j,mem,on⟩
    have ne : u≠v := by
      rintro rfl
      rw [selected_loopless] at edge
      cases edge
    exact List.any_eq_true.mpr ⟨v,List.mem_finRange _,by simp [ne,edge,seen]⟩
  · intro h
    obtain ⟨v,_,hit⟩ := List.any_eq_true.mp h
    obtain ⟨edge,seen⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).2
    obtain ⟨i,mem,on⟩ := (selected_adjacency p bits u v).mp edge
    exact List.any_eq_true.mpr ⟨(v,i),mem,by simp [on,seen]⟩

theorem rounds_sees_root (p : Instance) (bits : Bits p) (r : Fin p.n) (found : root p bits=some r) (k : Nat) :
    rounds p bits k r=true := by
  induction k with
  | zero => simp [rounds,found]
  | succ k ih => simp [rounds,step,ih]

theorem rounds_single (p : Instance) (bits : Bits p) (r : Fin p.n) (found : root p bits=some r) (k : Nat) :
    rounds p bits k=BoundedFrontier.rounds (adjacent (selected p bits)) r k := by
  induction k with
  | zero =>
    funext u
    by_cases atRoot : u=r
    · subst u; simp [rounds,BoundedFrontier.rounds,found]
    · apply Bool.eq_iff_iff.mpr
      simp [rounds,BoundedFrontier.rounds,found,atRoot,Ne.symm atRoot]
  | succ k ih =>
    funext u
    by_cases atRoot : u=r
    · subst u
      rw [rounds_sees_root p bits r found,BoundedFrontier.root_reached]
    · change step p bits (rounds p bits k) u=BoundedFrontier.step (adjacent (selected p bits)) r _ u
      rw [step_expanded,ih,BoundedFrontier.step,ite_eq_right atRoot]

theorem reaches_active (p : Instance) (bits : Bits p) :
    (∀ v,active p bits v=true → rounds p bits (p.n-1) v=true) ↔ connected p bits := by
  cases found : root p bits with
  | none =>
    have out (u : Fin p.n) : active p bits u=false := by
      cases h : active p bits u
      · rfl
      · exact False.elim (List.find?_eq_none.mp found u (List.mem_finRange u) h)
    constructor
    · intro _ _ u _ yes; rw [out u] at yes; cases yes
    · intro _ u yes; rw [out u] at yes; cases yes
  | some r =>
    have activeRoot : active p bits r=true := List.find?_some found
    have frontier (v : Fin p.n) :
        rounds p bits (p.n-1) v=true ↔ Connected (adjacent (selected p bits)) r v := by
      rw [rounds_single p bits r found]
      exact BoundedFrontier.exact_at_bound _ (OrderedEdgeConnectivity.symmetric _) r v
    constructor
    · intro all u v first last
      exact .join (WalkComponents.reverse (OrderedEdgeConnectivity.symmetric _) ((frontier u).mp (all u first)))
        ((frontier v).mp (all v last))
    · exact fun joined v hit => (frontier v).mpr (joined r v activeRoot hit)

end NPFormal.SteinerFrontier
