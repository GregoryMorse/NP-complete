import DeletionFanCutTransport
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionFanState
open TightCoverBudget DeletionFan DeletionFanCells DeletionFanCutTransport
open DeletionPortSwitches
open DeletionPorts (Direction origin destination)
open DeletionPortInventory (missed_iff)
open DeletionPortProduct (Certificate Cover one_selected)

structure State {n : Nat} {p : Fan n} (b : Islands p) (w : Vertex p → Bool) : Prop where
  localCuts : OnePer b w
  coverOutside : ∀ i,b.marked i=false → (coreMask w (edge p i).1 || coreMask w (edge p i).2)=true
  noAuxOutside : ∀ s : Satellite p,b.marked s.1=false → w (.inr s)=false

theorem of_inventory {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q)
    {w : Vertex p → Bool} (inv : DeletionFanInventory.Inventory p w (n-q) b.marked) : State b w := by
  have impossible (i : Fin p.edges.length) (no : b.marked i=false) (h : i∈missedEdges p (coreMask w)) : False := by
    have yes := inv.marked_misses i h
    rw [no] at yes
    contradiction
  refine ⟨from_inventory c inv,?_,?_⟩
  · intro i no
    cases l : coreMask w (edge p i).1 <;> cases r : coreMask w (edge p i).2 <;> simp
    exact impossible i no ((missed_iff p _ i).mpr ⟨l,r⟩)
  · intro s no
    exact Bool.eq_false_iff.mpr (fun h => impossible s.1 no ((inv.satellite_cut s).mp h))

theorem of_cover {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q) (a : Cover p q) :
    State b (extend a.val) := by
  refine ⟨from_local_counts ?_,fun i _ => a.property.1 (edge p i) (edge_member p i),fun _ _ => rfl⟩
  intro i
  have left := one_selected c a (i.val,false) i.property
  change a.val (edge p i.val).1=(false == a.val (edge p i.val).2) at left
  cases t : a.val (edge p i.val).2 <;> simp [slot,extend,left,t]

theorem outside_origin {n : Nat} {p : Fan n} {b : Islands p} (d : Direction p) (no : b.marked d.1=false) :
    label b (.inl (origin p d))=none := by
  simp [label,unmarked_origin b d no]

theorem replacement_state {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (choices : Mark b → Fin 3) : State b (replace w choices) := by
  refine ⟨replaced_one w choices,?_,?_⟩
  · intro i no
    have l : label b (.inl (edge p i).1)=none := outside_origin (i,false) no
    have r : label b (.inl (edge p i).2)=none := outside_origin (i,true) no
    simpa [coreMask,replace,l,r] using state.coverOutside i no
  · intro s no
    simpa [replace,label,no] using state.noAuxOutside s no

theorem satellite_cut_iff {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (s : Satellite p) :
    w (.inr s)=true ↔ w (.inl (edge p s.1).1)=false ∧ w (.inl (edge p s.1).2)=false := by
  by_cases marked : b.marked s.1=true
  · let i : Mark b := ⟨s.1,marked⟩
    have equal : s=satellite i := satellite_unique s marked
    change w (.inr s)=true ↔ w (slot i 0)=false ∧ w (slot i 1)=false
    have atSat : (.inr s : Vertex p)=slot i 2 := congrArg Sum.inr equal
    rw [atSat,state.localCuts i 0,state.localCuts i 1,state.localCuts i 2]
    rcases three (read w i) with eq | eq | eq <;> simp [eq]
  · have unmarked : b.marked s.1=false := Bool.eq_false_iff.mpr marked
    have meets := state.coverOutside s.1 unmarked
    rw [state.noAuxOutside s unmarked]
    simp only [Bool.false_eq_true,false_iff]
    rintro ⟨l,r⟩
    simp [coreMask,l,r] at meets

theorem retained_direction {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (a z : Fin n) (aKept : w (.inl a)=false) (zKept : w (.inl z)=false)
    (joined : adjacent p (.inl a) (.inl z)) :
    ∃ d : Direction p,b.marked d.1=true ∧ origin p d=a ∧ destination p d=z := by
  have indexed (u v : Fin n) (uKept : w (.inl u)=false) (vKept : w (.inl v)=false)
      (mem : (u,v)∈p.edges) : ∃ i : Fin p.edges.length,b.marked i=true ∧ edge p i=(u,v) := by
    obtain ⟨i,hit⟩ := List.mem_iff_get.mp mem
    change edge p i=(u,v) at hit
    refine ⟨i,?_,hit⟩
    cases mark : b.marked i
    · have valid := state.coverOutside i mark
      simp [coreMask,hit,uKept,vKept] at valid
    · rfl
  rcases joined with first | last
  · obtain ⟨i,marked,hit⟩ := indexed a z aKept zKept first
    exact ⟨(i,false),marked,congrArg Prod.fst hit,congrArg Prod.snd hit⟩
  · obtain ⟨i,marked,hit⟩ := indexed z a zKept aKept last
    exact ⟨(i,true),marked,congrArg Prod.snd hit,congrArg Prod.fst hit⟩

theorem retained_neighbors {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (a u v : Fin n) (aKept : w (.inl a)=false)
    (uKept : w (.inl u)=false) (vKept : w (.inl v)=false)
    (au : adjacent p (.inl a) (.inl u)) (av : adjacent p (.inl a) (.inl v)) : u=v := by
  obtain ⟨s,markS,startS,endS⟩ := retained_direction state a u aKept uKept au
  obtain ⟨t,_,startT,endT⟩ := retained_direction state a v aKept vKept av
  have same := b.separate s t markS (startS.trans startT.symm)
  rw [same] at endS
  exact endS.symm.trans endT

theorem satellite_leaf {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (s : Satellite p) (sKept : w (.inr s)=false) (a z : Vertex p)
    (aKept : w a=false) (zKept : w z=false) (sa : adjacent p (.inr s) a) (sz : adjacent p (.inr s) z) : a=z := by
  have forbids (l : w (.inl (edge p s.1).1)=false) (r : w (.inl (edge p s.1).2)=false) : False := by
    have cut := (satellite_cut_iff state s).mpr ⟨l,r⟩
    rw [sKept] at cut
    contradiction
  cases a with
  | inr a => contradiction
  | inl a =>
    cases z with
    | inr z => contradiction
    | inl z =>
      rcases sa with rfl | rfl <;> rcases sz with rfl | rfl
      · rfl
      · exact (forbids aKept zKept).elim
      · exact (forbids zKept aKept).elim
      · rfl

theorem forest {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool} (state : State b w) :
    ¬Nonempty (Cycle (adjacent p) w) := by
  intro ⟨cycle⟩
  have coreVertex (i : Fin cycle.order) : ∃ v,cycle.visit i=.inl v := by
    cases vertex : cycle.visit i with
    | inl v => exact ⟨v,rfl⟩
    | inr s =>
      have before := cycle.link (prev i)
      rw [next_prev,vertex] at before
      have after := cycle.link i
      rw [vertex] at after
      have kept : w (.inr s)=false := vertex ▸ cycle.retained i
      have eq := satellite_leaf state s kept _ _ (cycle.retained (prev i))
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
  have eq := retained_neighbors state a u v (center ▸ cycle.retained i) (previous ▸ cycle.retained _)
    (following ▸ cycle.retained _) (symmetric p _ _ before) after
  exact prev_ne_next cycle.large i (cycle.injective (previous.trans ((congrArg Sum.inl eq).trans following.symm)))

def color {n : Nat} {p : Fan n} (b : Islands p) (w : Vertex p → Bool) : Vertex p → Bool
  | .inr _ => true
  | .inl v => match locate b v with
    | none => false
    | some d => d.2 && !(coreMask w (destination p d))

theorem neighbor_color {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (s : Satellite p) (v : Fin n) (sKept : w (.inr s)=false)
    (vKept : w (.inl v)=false) (joined : adjacent p (.inr s) (.inl v)) : color b w (.inl v)=false := by
  cases find : locate b v with
  | none => simp [color,find]
  | some d =>
    obtain ⟨marked,source⟩ := locate_facts b v d find
    have no : coreMask w (destination p d)=true := by
      have paired : ∃ side : Bool,d=(s.1,side) := by
        rcases joined with h | h
        · exact ⟨false,b.separate d (s.1,false) marked (source.trans h)⟩
        · exact ⟨true,b.separate d (s.1,true) marked (source.trans h)⟩
      obtain ⟨side,eq⟩ := paired
      apply Decidable.byContradiction
      intro notTrue
      have no := Bool.eq_false_iff.mpr notTrue
      rw [eq] at source no
      cases side
      · change (edge p s.1).1=v at source
        have cut := (satellite_cut_iff state s).mpr ⟨source.symm ▸ vKept,no⟩
        rw [sKept] at cut
        contradiction
      · change (edge p s.1).2=v at source
        have cut := (satellite_cut_iff state s).mpr ⟨no,source.symm ▸ vKept⟩
        rw [sKept] at cut
        contradiction
    simp [color,find,no]

theorem bipartite {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool} (state : State b w) :
    Bipartite (adjacent p) w := by
  refine ⟨color b w,?_⟩
  intro u v uKept vKept joined
  cases u with
  | inl u =>
    cases v with
    | inl v =>
      obtain ⟨d,marked,a,z⟩ := retained_direction state u v uKept vKept joined
      have left : locate b u=some d := a ▸ locate_origin b d marked
      have right : locate b v=some (opposite d) := by
        have pos := (opposite_origin p d).trans z
        exact pos ▸ locate_origin b (opposite d) marked
      have back : destination p (opposite d)=origin p d := by
        obtain ⟨i,side⟩ := d
        cases side <;> rfl
      have rk : coreMask w (destination p (opposite d))=false := by
        rw [back,a]
        exact uKept
      have lk : coreMask w (destination p d)=false := z.symm ▸ vKept
      simp only [color,left,right,lk,rk,Bool.not_false,Bool.and_true]
      cases side : d.2 <;> simp [opposite,side]
    | inr s =>
      change color b w (.inl u)≠true
      rw [neighbor_color state s u vKept uKept (symmetric p _ _ joined)]
      decide
  | inr s =>
    cases v with
    | inl v =>
      change true≠color b w (.inl v)
      rw [neighbor_color state s v uKept vKept joined]
      decide
    | inr t => contradiction

theorem valid_graph {n : Nat} {p : Fan n} {b : Islands p} {w : Vertex p → Bool}
    (state : State b w) (mode : Mode) : acceptsGraph p mode w := by
  cases mode
  · exact forest state
  · exact bipartite state

end NPFormal.DeletionFanState
