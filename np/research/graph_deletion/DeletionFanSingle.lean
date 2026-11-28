import DeletionPorts
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionFanSingle
open TightCoverBudget DeletionFan
open DeletionPorts (Direction origin)

def Isolated {n : Nat} (p : Fan n) (i : Fin p.edges.length) : Prop :=
  ∀ a b : Direction p,a.1=i → origin p a=origin p b → a=b

/-- Move a cover's chosen cut on a thin isolated pair to its satellite. -/
def splice {n : Nat} {p : Fan n} (d : Direction p) (core : Fin n → Bool) : Vertex p → Bool
  | .inl v => if v=origin p d then false else core v
  | .inr s => decide (s.1=d.1)

theorem both_retained {n : Nat} {p : Fan n} (core : Fin n → Bool) (i : Fin p.edges.length)
    (left : core (edge p i).1=(false == core (edge p i).2)) :
    let d : Direction p := (i,core (edge p i).2)
    splice d core (.inl (edge p i).1)=false ∧ splice d core (.inl (edge p i).2)=false := by
  dsimp only
  cases right : core (edge p i).2 <;> simp [splice,origin,right,left]

theorem retained_index {n : Nat} {p : Fan n} (d : Direction p) (isolated : Isolated p d.1)
    (core : Fin n → Bool) (coversCore : covers p.edges core) (i : Fin p.edges.length)
    (left : splice d core (.inl (edge p i).1)=false) (right : splice d core (.inl (edge p i).2)=false) : i=d.1 := by
  by_cases same : i=d.1
  · exact same
  · have distinct (side : Bool) : origin p (i,side)≠origin p d := fun e =>
      same (congrArg Prod.fst (isolated d (i,side) rfl e.symm)).symm
    have a : (edge p i).1≠origin p d := distinct false
    have z : (edge p i).2≠origin p d := distinct true
    simp [splice,a,z] at left right
    have seen := coversCore (edge p i) (edge_member p i)
    simp [left,right] at seen

def PairLink {n : Nat} (pair : Fin n × Fin n) (a z : Fin n) : Prop :=
  (a=pair.1 ∧ z=pair.2) ∨ (a=pair.2 ∧ z=pair.1)

theorem retained_pair {n : Nat} {p : Fan n} (d : Direction p) (isolated : Isolated p d.1)
    (core : Fin n → Bool) (coversCore : covers p.edges core) (a z : Fin n)
    (keepA : splice d core (.inl a)=false) (keepZ : splice d core (.inl z)=false)
    (edgeAZ : adjacent p (.inl a) (.inl z)) : PairLink (edge p d.1) a z := by
  have indexed (u v : Fin n) (uKept : splice d core (.inl u)=false) (vKept : splice d core (.inl v)=false)
      (uv : (u,v)∈p.edges) : (u,v)=edge p d.1 := by
    obtain ⟨i,pos⟩ := List.mem_iff_get.mp uv
    change edge p i=(u,v) at pos
    have id := retained_index d isolated core coversCore i (by simpa [pos] using uKept) (by simpa [pos] using vKept)
    exact pos.symm.trans (congrArg (edge p) id)
  rcases edgeAZ with az | za
  · have eq := indexed a z keepA keepZ az
    exact Or.inl ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
  · have eq := indexed z a keepZ keepA za
    exact Or.inr ⟨congrArg Prod.snd eq,congrArg Prod.fst eq⟩

theorem satellite_leaf {n : Nat} {p : Fan n} (d : Direction p) (isolated : Isolated p d.1)
    (core : Fin n → Bool) (coversCore : covers p.edges core) (s : Satellite p)
    (keepS : splice d core (.inr s)=false) (a z : Vertex p)
    (keepA : splice d core a=false) (keepZ : splice d core z=false)
    (sa : adjacent p (.inr s) a) (sz : adjacent p (.inr s) z) : a=z := by
  have other : s.1≠d.1 := by simpa [splice] using keepS
  cases a with
  | inr a => contradiction
  | inl a =>
    cases z with
    | inr z => contradiction
    | inl z =>
      rcases sa with rfl | rfl <;> rcases sz with rfl | rfl
      · rfl
      · exact (other (retained_index d isolated core coversCore s.1 keepA keepZ)).elim
      · exact (other (retained_index d isolated core coversCore s.1 keepZ keepA)).elim
      · rfl

theorem pair_unique {n : Nat} (pair : Fin n × Fin n) (distinct : pair.1≠pair.2)
    (a u v : Fin n) (first : PairLink pair a u) (last : PairLink pair a v) : u=v := by
  rcases first with ⟨left,rfl⟩ | ⟨right,rfl⟩ <;> rcases last with ⟨l,rfl⟩ | ⟨r,rfl⟩
  · rfl
  · exact (distinct (left.symm.trans r)).elim
  · exact (distinct (l.symm.trans right)).elim
  · rfl

theorem splice_graph {n : Nat} {p : Fan n} (d : Direction p) (isolated : Isolated p d.1)
    (core : Fin n → Bool) (coversCore : covers p.edges core) (mode : Mode) :
    acceptsGraph p mode (splice d core) := by
  have link := retained_pair d isolated core coversCore
  have distinct := p.loopless (edge p d.1) (edge_member p d.1)
  cases mode with
  | forest =>
    intro ⟨cycle⟩
    have coreVertex (i : Fin cycle.order) : ∃ v,cycle.visit i=.inl v := by
      cases vertex : cycle.visit i with
      | inl v => exact ⟨v,rfl⟩
      | inr s =>
        have before := cycle.link (prev i)
        rw [next_prev,vertex] at before
        have after := cycle.link i
        rw [vertex] at after
        have kept : splice d core (.inr s)=false := vertex ▸ cycle.retained i
        have eq := satellite_leaf d isolated core coversCore s kept _ _ (cycle.retained (prev i))
          (cycle.retained (next i)) (symmetric p _ _ before) after
        exact (prev_ne_next cycle.large i (cycle.injective eq)).elim
    let i : Fin cycle.order := ⟨0,by have large := cycle.large; omega⟩
    obtain ⟨a,center⟩ := coreVertex i
    obtain ⟨u,previous⟩ := coreVertex (prev i)
    obtain ⟨v,following⟩ := coreVertex (next i)
    have before := cycle.link (prev i)
    have after := cycle.link i
    rw [next_prev,previous,center] at before
    rw [center,following] at after
    have aKept := center ▸ cycle.retained i
    have uKept := previous ▸ cycle.retained (prev i)
    have vKept := following ▸ cycle.retained (next i)
    have eq := pair_unique _ distinct a u v
      (link a u aKept uKept (symmetric p _ _ before)) (link a v aKept vKept after)
    exact prev_ne_next cycle.large i (cycle.injective (previous.trans ((congrArg Sum.inl eq).trans following.symm)))
  | oddCycle =>
    let color : Vertex p → Bool
      | .inl v => decide (v=(edge p d.1).2)
      | .inr _ => true
    refine ⟨color,?_⟩
    have special (s : Satellite p) (v : Fin n) (kept : splice d core (.inr s)=false)
        (join : adjacent p (.inr s) (.inl v)) : color (.inl v)=false := by
      change decide (v=(edge p d.1).2)=false
      apply decide_eq_false
      intro equal
      have no : s.1≠d.1 := by simpa [splice] using kept
      have neq (side : Bool) : origin p (s.1,side)≠origin p (d.1,true) :=
        fun same => no (congrArg Prod.fst (isolated (d.1,true) (s.1,side) rfl same.symm)).symm
      rcases join with rfl | rfl
      · exact neq false equal
      · exact neq true equal
    intro u v uKept vKept joined
    cases u with
    | inl a =>
      cases v with
      | inl z =>
        rcases link a z uKept vKept joined with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> simp [color,distinct]
      | inr s => simp [color,special s a vKept (symmetric p _ _ joined)]
    | inr s =>
      cases v with
      | inl z => simp [color,special s z uKept joined]
      | inr t => contradiction

theorem core_cut_removed {n : Nat} {p : Fan n} (d : Direction p) (core : Fin n → Bool)
    (chosen : core (origin p d)=true) :
    selectedCount (coreMask (splice d core))+1=selectedCount core := by
  let v := origin p d
  let old := (List.finRange n).filter core
  let rem := (List.finRange n).filter (coreMask (splice d core))
  have remMem (a : Fin n) : a∈rem ↔ a≠v ∧ core a=true := by
    by_cases same : a=v <;> simp [rem,coreMask,splice,v,same]
  have oldMem (a : Fin n) : a∈old ↔ core a=true := by simp [old]
  have distinct : (v::rem).Nodup :=
    List.nodup_cons.mpr ⟨fun h => (remMem v).mp h |>.1 rfl,(List.nodup_finRange _).filter _⟩
  have added : v::rem ⊆ old := by
    intro a member
    apply (oldMem a).mpr
    rcases List.mem_cons.mp member with rfl | previous
    · exact chosen
    · exact ((remMem a).mp previous).2
  have complete : old ⊆ v::rem := by
    intro a member
    by_cases same : a=v
    · exact List.mem_cons.mpr (Or.inl same)
    · exact List.mem_cons.mpr (Or.inr ((remMem a).mpr ⟨same,(oldMem a).mp member⟩))
  have clean : old.Nodup := (List.nodup_finRange n).filter core
  exact Nat.le_antisymm (distinct.length_le_of_subset added) (clean.length_le_of_subset complete)

theorem satellite_cut_added {n : Nat} {p : Fan n} (d : Direction p) (core : Fin n → Bool)
    (thin : p.width d.1=1) : (deletedAux p (splice d core)).length=1 := by
  let s : Satellite p := ⟨d.1,⟨0,by omega⟩⟩
  have found : s∈deletedAux p (splice d core) :=
    List.mem_filter.mpr ⟨satellite_member p s,by simp [splice,s]⟩
  have included : deletedAux p (splice d core) ⊆ [s] := by
    intro x member
    obtain ⟨i,k⟩ := x
    have edgeEq : i=d.1 := of_decide_eq_true (List.mem_filter.mp member).2
    subst i
    have val : k.val=0 := by
      have fit := k.isLt
      omega
    have eq : k=⟨0,by omega⟩ := Fin.ext val
    simp [s,eq]
  have unique : (deletedAux p (splice d core)).Nodup :=
    (disjoint_bundles p (List.finRange p.edges.length) (List.nodup_finRange _)).filter _
  have small := unique.length_le_of_subset included
  have some := List.length_pos_of_mem found
  simp only [List.length_singleton] at small
  omega

theorem splice_accepts {n : Nat} {p : Fan n} (d : Direction p) (isolated : Isolated p d.1)
    (thin : p.width d.1=1) (core : Fin n → Bool) (coversCore : covers p.edges core)
    (chosen : core (origin p d)=true) (mode : Mode) (k : Nat) (within : selectedCount core≤k) :
    accepts p mode k (splice d core) := by
  refine ⟨splice_graph d isolated core coversCore mode,?_⟩
  rw [satellite_cut_added d core thin,core_cut_removed d core chosen]
  exact within

end NPFormal.DeletionFanSingle
