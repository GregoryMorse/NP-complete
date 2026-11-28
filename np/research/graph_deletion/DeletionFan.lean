import TightCoverBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionFan
open TightCoverBudget

def next {k : Nat} (i : Fin k) : Fin k :=
  if h : i.val+1<k then ⟨i.val+1,h⟩ else ⟨0,Nat.zero_lt_of_lt i.isLt⟩

def prev {k : Nat} (i : Fin k) : Fin k :=
  if i.val=0 then ⟨k-1,by have b := i.isLt; omega⟩ else ⟨i.val-1,by have b := i.isLt; omega⟩

theorem next_prev {k : Nat} (i : Fin k) : next (prev i)=i := by
  have bound := i.isLt
  apply Fin.ext
  by_cases zero : i.val=0
  · have wrap : ¬(k-1+1<k) := by omega
    simp [prev,next,zero,wrap]
  · have advance : i.val-1+1<k := by omega
    simp [prev,next,zero,advance,show i.val-1+1=i.val by omega]

theorem prev_ne_next {k : Nat} (large : 3≤k) (i : Fin k) : prev i≠next i := by
  intro eq
  have bound := i.isLt
  have small : 1<k := by omega
  have values := congrArg Fin.val eq
  by_cases zero : i.val=0 <;> by_cases advance : i.val+1<k <;>
    simp [prev,next,zero,advance,small] at values <;> omega

structure Cycle {V : Type} (adjacent : V → V → Prop) (deleted : V → Bool) where
  order : Nat
  large : 3≤order
  visit : Fin order → V
  injective : ∀ {i j},visit i=visit j → i=j
  retained : ∀ i,deleted (visit i)=false
  link : ∀ i,adjacent (visit i) (visit (next i))

def Bipartite {V : Type} (adjacent : V → V → Prop) (deleted : V → Bool) : Prop :=
  ∃ colors : V → Bool,∀ a b,deleted a=false → deleted b=false → adjacent a b → colors a≠colors b

private theorem three_cases (i : Fin 3) : i=0 ∨ i=1 ∨ i=2 := by
  have bound := i.isLt
  have vals : i.val=0 ∨ i.val=1 ∨ i.val=2 := by omega
  rcases vals with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

def triangleVertex {V : Type} (a b c : V) (i : Fin 3) : V :=
  if i.val=0 then a else if i.val=1 then b else c

def triangleCycle {V : Type} (adjacent : V → V → Prop) (deleted : V → Bool) (a b c : V)
    (ab : a≠b) (bc : b≠c) (ca : c≠a) (aliveA : deleted a=false) (aliveB : deleted b=false)
    (aliveC : deleted c=false) (eab : adjacent a b) (ebc : adjacent b c) (eca : adjacent c a) :
    Cycle adjacent deleted where
  order := 3
  large := by decide
  visit := triangleVertex a b c
  injective := by
    intro i j same
    rcases three_cases i with rfl | rfl | rfl <;> rcases three_cases j with rfl | rfl | rfl <;>
      simp_all [triangleVertex,Ne.symm ab,Ne.symm bc,Ne.symm ca]
  retained := by
    intro i
    rcases three_cases i with rfl | rfl | rfl <;> assumption
  link := by
    intro i
    rcases three_cases i with rfl | rfl | rfl <;> assumption

theorem triangle_not_bipartite {V : Type} (adjacent : V → V → Prop) (deleted : V → Bool) (a b c : V)
    (aliveA : deleted a=false) (aliveB : deleted b=false) (aliveC : deleted c=false)
    (eab : adjacent a b) (ebc : adjacent b c) (eca : adjacent c a) : ¬Bipartite adjacent deleted := by
  intro ⟨colors,proper⟩
  have ab := proper a b aliveA aliveB eab
  have bc := proper b c aliveB aliveC ebc
  have ca := proper c a aliveC aliveA eca
  cases h₁ : colors a <;> cases h₂ : colors b <;> cases h₃ : colors c <;> simp_all

structure Fan (n : Nat) where
  edges : Edges n
  width : Fin edges.length → Nat
  loopless : ∀ e∈edges,e.1≠e.2

abbrev Satellite {n : Nat} (p : Fan n) := Σ e : Fin p.edges.length, Fin (p.width e)
abbrev Vertex {n : Nat} (p : Fan n) := Fin n ⊕ Satellite p

def edge {n : Nat} (p : Fan n) (i : Fin p.edges.length) : Fin n × Fin n := p.edges[i.val]'i.isLt

theorem edge_member {n : Nat} (p : Fan n) (i : Fin p.edges.length) : edge p i∈p.edges := List.getElem_mem _

def adjacent {n : Nat} (p : Fan n) : Vertex p → Vertex p → Prop
  | .inl u,.inl v => (u,v)∈p.edges ∨ (v,u)∈p.edges
  | .inl u,.inr s => u=(edge p s.1).1 ∨ u=(edge p s.1).2
  | .inr s,.inl u => u=(edge p s.1).1 ∨ u=(edge p s.1).2
  | .inr _,.inr _ => False

theorem symmetric {n : Nat} (p : Fan n) (a b : Vertex p) : adjacent p a b → adjacent p b a := by
  cases a <;> cases b <;> simp [adjacent,or_comm]

def coreMask {n : Nat} {p : Fan n} (w : Vertex p → Bool) (i : Fin n) : Bool := w (.inl i)

theorem no_retained_core_edge {n : Nat} (p : Fan n) (w : Vertex p → Bool)
    (cover : covers p.edges (coreMask w)) (u v : Fin n) (hu : w (.inl u)=false) (hv : w (.inl v)=false) :
    ¬adjacent p (.inl u) (.inl v) := by
  intro joined
  rcases joined with forward | reverse
  · have sees := cover (u,v) forward
    simp [coreMask,hu,hv] at sees
  · have sees := cover (v,u) reverse
    simp [coreMask,hu,hv] at sees

theorem satellite_degree {n : Nat} (p : Fan n) (w : Vertex p → Bool) (cover : covers p.edges (coreMask w))
    (s : Satellite p) (a b : Vertex p) (aliveA : w a=false) (aliveB : w b=false)
    (sa : adjacent p (.inr s) a) (sb : adjacent p (.inr s) b) : a=b := by
  cases a with
  | inr x => exact False.elim sa
  | inl a =>
    cases b with
    | inr y => exact False.elim sb
    | inl b =>
      have hit := cover (edge p s.1) (edge_member _ _)
      rcases sa with rfl | rfl <;> rcases sb with rfl | rfl <;> simp_all [coreMask]

theorem cover_forest {n : Nat} (p : Fan n) (w : Vertex p → Bool) (cover : covers p.edges (coreMask w)) :
    ¬Nonempty (Cycle (adjacent p) w) := by
  intro ⟨cycle⟩
  have noSatellite (j : Fin cycle.order) (s : Satellite p) (eq : cycle.visit j=.inr s) : False := by
    have before := cycle.link (prev j)
    rw [next_prev,eq] at before
    have after := cycle.link j
    rw [eq] at after
    have equal := satellite_degree p w cover s _ _ (cycle.retained _) (cycle.retained _) (symmetric p _ _ before) after
    exact prev_ne_next cycle.large j (cycle.injective equal)
  let first : Fin cycle.order := ⟨0,by have h := cycle.large; omega⟩
  cases hx : cycle.visit first with
  | inr s => exact noSatellite first s hx
  | inl x =>
    cases hy : cycle.visit (next first) with
    | inr s => exact noSatellite (next first) s hy
    | inl y =>
      have ha := cycle.retained first
      have hb := cycle.retained (next first)
      have edge := cycle.link first
      rw [hx] at ha
      rw [hy] at hb
      rw [hx,hy] at edge
      exact no_retained_core_edge p w cover x y ha hb edge

theorem cover_bipartite {n : Nat} (p : Fan n) (w : Vertex p → Bool) (H : covers p.edges (coreMask w)) :
    Bipartite (adjacent p) w := by
  refine ⟨fun v => match v with | .inl _ => false | .inr _ => true,?_⟩
  intro a b ha hb link
  cases a with
  | inl a =>
    cases b with
    | inl b => exact False.elim (no_retained_core_edge p w H a b ha hb link)
    | inr b => change false≠true; decide
  | inr a =>
    cases b with
    | inl b => change true≠false; decide
    | inr b => exact False.elim link

theorem triangle_edges {n : Nat} (p : Fan n) (s : Satellite p) :
    adjacent p (.inl (edge p s.1).1) (.inl (edge p s.1).2) ∧
    adjacent p (.inl (edge p s.1).2) (.inr s) ∧ adjacent p (.inr s) (.inl (edge p s.1).1) :=
  ⟨Or.inl (edge_member p s.1),Or.inr rfl,Or.inl rfl⟩

theorem uncovered_satellite_forest {n : Nat} (p : Fan n) (w : Vertex p → Bool)
    (forest : ¬Nonempty (Cycle (adjacent p) w)) (s : Satellite p)
    (a : w (.inl (edge p s.1).1)=false) (b : w (.inl (edge p s.1).2)=false) : w (.inr s)=true := by
  cases h : w (.inr s)
  · obtain ⟨ab,bs,sa⟩ := triangle_edges p s
    apply False.elim
    apply forest
    refine ⟨triangleCycle (adjacent p) w _ _ _ ?_ (by simp) (by simp) a b h ab bs sa⟩
    intro e
    exact p.loopless (edge p s.1) (edge_member p s.1) (Sum.inl.inj e)
  · rfl

theorem uncovered_satellite_bipartite {n : Nat} (p : Fan n) (w : Vertex p → Bool)
    (bipartite : Bipartite (adjacent p) w) (s : Satellite p)
    (a : w (.inl (edge p s.1).1)=false) (b : w (.inl (edge p s.1).2)=false) : w (.inr s)=true := by
  cases h : w (.inr s)
  · obtain ⟨ab,bs,sa⟩ := triangle_edges p s
    exact False.elim (triangle_not_bipartite (adjacent p) w _ _ _ a b h ab bs sa bipartite)
  · rfl

def bundle {n : Nat} (p : Fan n) (i : Fin p.edges.length) : List (Satellite p) :=
  (List.finRange (p.width i)).map (fun j => ⟨i,j⟩)

theorem bundle_nodup {n : Nat} (p : Fan n) (i : Fin p.edges.length) : (bundle p i).Nodup := by
  unfold bundle List.Nodup
  rw [List.pairwise_map]
  apply (List.nodup_finRange (p.width i)).imp
  intro a b distinct eq
  exact distinct (Fin.ext (congrArg (fun s : Satellite p => s.2.val) eq))

theorem disjoint_bundles {n : Nat} (p : Fan n) (ids : List (Fin p.edges.length)) (unique : ids.Nodup) :
    (ids.flatMap (bundle p)).Nodup := by
  induction ids with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨fresh,restUnique⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨bundle_nodup p i,ih restUnique,?_⟩
    intro a ha b hb eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,inRest,within⟩ := List.mem_flatMap.mp hb
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp within
    have same : i=j := congrArg Sigma.fst eq
    exact fresh (same.symm ▸ inRest)

def satellites {n : Nat} (p : Fan n) : List (Satellite p) :=
  (List.finRange p.edges.length).flatMap (bundle p)

theorem satellite_member {n : Nat} (p : Fan n) (s : Satellite p) : s∈satellites p :=
  List.mem_flatMap.mpr ⟨s.1,List.mem_finRange _,List.mem_map.mpr ⟨s.2,List.mem_finRange _,rfl⟩⟩

def deletedAux {n : Nat} (p : Fan n) (w : Vertex p → Bool) : List (Satellite p) :=
  (satellites p).filter (fun s => w (.inr s))

def missedEdges {n : Nat} (p : Fan n) (w : Fin n → Bool) : List (Fin p.edges.length) :=
  (List.finRange p.edges.length).filter (fun i => !(w (edge p i).1 || w (edge p i).2))

theorem missed_edges_length {n : Nat} (p : Fan n) (w : Fin n → Bool) :
    (missedEdges p w).length=(uncovered p.edges w).length := by
  have ordered : (List.finRange p.edges.length).map (edge p)=p.edges := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  have count := congrArg (fun es : Edges n => (uncovered es w).length) ordered
  simpa only [uncovered,List.filter_map,List.length_map,Function.comp_def,missedEdges] using count

inductive Mode where
  | forest
  | oddCycle

def acceptsGraph {n : Nat} (p : Fan n) (mode : Mode) (w : Vertex p → Bool) : Prop :=
  match mode with
  | .forest => ¬Nonempty (Cycle (adjacent p) w)
  | .oddCycle => Bipartite (adjacent p) w

theorem cover_accepts_graph {n : Nat} (p : Fan n) (mode : Mode) (w : Vertex p → Bool)
    (valid : covers p.edges (coreMask w)) : acceptsGraph p mode w := by
  cases mode
  · exact cover_forest p w valid
  · exact cover_bipartite p w valid

theorem weighted_charges {n : Nat} (p : Fan n) (mode : Mode) (w : Vertex p → Bool)
    (good : acceptsGraph p mode w) :
    ((missedEdges p (coreMask w)).map p.width).sum≤(deletedAux p w).length := by
  let missed := missedEdges p (coreMask w)
  have independent : ((missed.map (bundle p)).flatten).Nodup := by
    rw [← List.flatMap_def]
    exact disjoint_bundles p missed ((List.nodup_finRange _).filter _)
  have paid : ∀ group∈missed.map (bundle p),∀ s∈group,s∈deletedAux p w := by
    intro group inGroups s inGroup
    obtain ⟨i,bad,rfl⟩ := List.mem_map.mp inGroups
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inGroup
    have endpoints := (List.mem_filter.mp bad).2
    have a : w (.inl (edge p i).1)=false := by
      cases h : w (.inl (edge p i).1) <;> simp [coreMask,h] at endpoints ⊢
    have b : w (.inl (edge p i).2)=false := by
      cases h : w (.inl (edge p i).2) <;> simp [coreMask,h] at endpoints ⊢
    apply List.mem_filter.mpr
    refine ⟨satellite_member p _,?_⟩
    cases mode
    · exact uncovered_satellite_forest p w good ⟨i,j⟩ a b
    · exact uncovered_satellite_bipartite p w good ⟨i,j⟩ a b
  simpa only [List.map_map,Function.comp_def,bundle,List.length_map,List.length_finRange]
    using private_charge_sum _ _ independent paid

theorem accepted_charges {n : Nat} (p : Fan n) (mode : Mode) (w : Vertex p → Bool)
    (good : acceptsGraph p mode w) (quota : Nat) (width : ∀ i,quota≤p.width i) :
    quota*(uncovered p.edges (coreMask w)).length≤(deletedAux p w).length := by
  rw [← missed_edges_length p (coreMask w)]
  exact Nat.le_trans (minimum_payment_sum _ p.width quota (fun i _ => width i))
    (weighted_charges p mode w good)

def accepts {n : Nat} (p : Fan n) (mode : Mode) (budget : Nat) (w : Vertex p → Bool) : Prop :=
  acceptsGraph p mode w ∧ selectedCount (coreMask w)+(deletedAux p w).length≤budget

def extend {n : Nat} {p : Fan n} (w : Fin n → Bool) : Vertex p → Bool
  | .inl v => w v
  | .inr _ => false

theorem extend_cover {n : Nat} (p : Fan n) (mode : Mode) (k : Nat) (w : Fin n → Bool)
    (cover : covers p.edges w) (bound : selectedCount w≤k) : accepts p mode k (extend w) := by
  refine ⟨cover_accepts_graph p mode (extend w) cover,?_⟩
  have empty : deletedAux p (extend w)=[] := by
    apply List.filter_eq_nil_iff.mpr
    intro s _
    simp [extend]
  change selectedCount w+(deletedAux p (extend w)).length≤k
  simpa [empty] using bound

theorem core_restrict {n : Nat} {p : Fan n} (w : Fin n → Bool) : coreMask (extend (p := p) w)=w := rfl

theorem extend_restrict {n : Nat} (p : Fan n) (w : Vertex p → Bool) (empty : (deletedAux p w).length=0) :
    extend (coreMask w)=w := by
  funext v
  cases v with
  | inl v => rfl
  | inr s =>
    change false=w (.inr s)
    cases h : w (.inr s)
    · rfl
    · have member : s∈deletedAux p w := List.mem_filter.mpr ⟨satellite_member _ _,h⟩
      have positive := List.length_pos_of_mem member
      omega

theorem exact_witnesses {n : Nat} (p : Fan n) (mode : Mode) (k : Nat) (w : Vertex p → Bool)
    (lower : ∀ x,covers p.edges x → k≤selectedCount x)
    (one : ∀ i,1≤p.width i) (two : k=0 ∨ ∀ i,2≤p.width i) :
    accepts p mode k w ↔ covers p.edges (coreMask w) ∧ selectedCount (coreMask w)=k ∧ w=extend (coreMask w) := by
  constructor
  · intro ⟨good,bound⟩
    have charge : (uncovered p.edges (coreMask w)).length≤(deletedAux p w).length := by
      simpa only [Nat.one_mul] using accepted_charges p mode w good 1 one
    have twice : k=0 ∨ 2*(uncovered p.edges (coreMask w)).length≤(deletedAux p w).length :=
      two.imp_right (accepted_charges p mode w good 2)
    obtain ⟨cover,tight,noAux⟩ := exact_core p.edges (coreMask w) k _ lower charge twice bound
    exact ⟨cover,tight,(extend_restrict p w noAux).symm⟩
  · intro ⟨cover,tight,representation⟩
    have emitted := extend_cover p mode k (coreMask w) cover (Nat.le_of_eq tight)
    exact representation ▸ emitted

theorem decision {n : Nat} (p : Fan n) (mode : Mode) (k : Nat) (one : ∀ i,1≤p.width i) :
    (∃ w,accepts p mode k w) ↔ ∃ core,covers p.edges core ∧ selectedCount core≤k := by
  constructor
  · intro ⟨w,good,bound⟩
    have charge : (uncovered p.edges (coreMask w)).length≤(deletedAux p w).length := by
      simpa only [Nat.one_mul] using accepted_charges p mode w good 1 one
    exact ⟨repair p.edges (coreMask w),decision_repair p.edges (coreMask w) k _ charge bound⟩
  · intro ⟨core,cover,within⟩
    exact ⟨extend core,extend_cover p mode k core cover within⟩

def emittedVertices {n : Nat} (p : Fan n) : List (Vertex p) :=
  (List.finRange n).map Sum.inl ++ (satellites p).map Sum.inr

def emittedEdges {n : Nat} (p : Fan n) : List (Vertex p × Vertex p) :=
  p.edges.map (fun e => (.inl e.1,.inl e.2)) ++
    (satellites p).flatMap (fun s => [(.inl (edge p s.1).1,.inr s),(.inl (edge p s.1).2,.inr s)])

theorem emitted_adjacency {n : Nat} (p : Fan n) (a b : Vertex p) :
    (a,b)∈emittedEdges p ∨ (b,a)∈emittedEdges p ↔ adjacent p a b := by
  cases a <;> cases b <;>
    simp [emittedEdges,adjacent,List.mem_map,List.mem_flatMap,satellite_member,eq_comm,exists_or]

theorem emitted_sizes {n : Nat} (p : Fan n) :
    (emittedVertices p).length=n+((List.finRange p.edges.length).map p.width).sum ∧
    (emittedEdges p).length=p.edges.length+2*((List.finRange p.edges.length).map p.width).sum := by
  have inventory (ids : List (Fin p.edges.length)) :
      (ids.flatMap (bundle p)).length=(ids.map p.width).sum := by
    induction ids with
    | nil => rfl
    | cons e tail ih => simp [bundle,ih,List.flatMap_cons]
  have auxiliary (slots : List (Satellite p)) : (slots.flatMap (fun s =>
      ([(Sum.inl (edge p s.1).1,Sum.inr s),(Sum.inl (edge p s.1).2,Sum.inr s)] :
        List (Vertex p × Vertex p)))).length=2*slots.length := by
    induction slots with
    | nil => rfl
    | cons s tail ih => simp [List.flatMap_cons,ih,Nat.mul_succ,Nat.add_comm] <;> omega
  have satCount : (satellites p).length=((List.finRange p.edges.length).map p.width).sum :=
    inventory (List.finRange p.edges.length)
  constructor
  · simp [emittedVertices,satCount]
  · simp [emittedEdges,auxiliary,satCount]

theorem degree_one_forest {V : Type} (adjacent : V → V → Prop) (w : V → Bool)
    (symm : ∀ a b,adjacent a b → adjacent b a)
    (one : ∀ v a b,w v=false → w a=false → w b=false → adjacent v a → adjacent v b → a=b) :
    ¬Nonempty (Cycle adjacent w) := by
  intro ⟨cycle⟩
  let zero : Fin cycle.order := ⟨0,by have large := cycle.large; omega⟩
  have before := cycle.link (prev zero)
  rw [next_prev] at before
  have equal := one _ _ _ (cycle.retained zero) (cycle.retained (prev zero)) (cycle.retained (next zero))
    (symm _ _ before) (cycle.link zero)
  exact prev_ne_next cycle.large zero (cycle.injective equal)

def oneCopyEdge : Fan 2 :=
  ⟨[(0,1)],fun _ => 1,by
    intro e h
    simp only [List.mem_singleton] at h
    subst e
    decide⟩

def deleteSatellite : Vertex oneCopyEdge → Bool
  | .inl _ => false
  | .inr _ => true

private theorem one_copy_neighbor (u v : Fin 2) :
    adjacent oneCopyEdge (.inl u) (.inl v) → v.val=1-u.val := by
  change ((u,v)∈([(0,1)] : Edges 2) ∨ (v,u)∈([(0,1)] : Edges 2)) → v.val=1-u.val
  revert u v
  decide

private theorem one_copy_color (u v : Fin 2) :
    adjacent oneCopyEdge (.inl u) (.inl v) → decide (u.val=1)≠decide (v.val=1) := by
  change ((u,v)∈([(0,1)] : Edges 2) ∨ (v,u)∈([(0,1)] : Edges 2)) →
    decide (u.val=1)≠decide (v.val=1)
  revert u v
  decide

theorem one_copy_extra_witness (mode : Mode) :
    accepts oneCopyEdge mode 1 deleteSatellite ∧ ¬covers oneCopyEdge.edges (coreMask deleteSatellite) := by
  have graph : acceptsGraph oneCopyEdge mode deleteSatellite := by
    cases mode
    · apply degree_one_forest _ _ (symmetric oneCopyEdge)
      intro v a b hv ha hb va vb
      cases v <;> cases a <;> cases b <;> try contradiction
      exact congrArg Sum.inl (Fin.ext ((one_copy_neighbor _ _ va).trans (one_copy_neighbor _ _ vb).symm))
    · refine ⟨(fun v => match v with | .inl u => decide (u.val=1) | .inr _ => false),?_⟩
      intro a b ha hb link
      cases a <;> cases b <;> try contradiction
      exact one_copy_color _ _ link
  refine ⟨⟨graph,by decide⟩,?_⟩
  intro valid
  have bad := valid (0,1) (by simp [oneCopyEdge])
  simp [coreMask,deleteSatellite] at bad

def noCopyMatching : Fan 4 :=
  ⟨[(0,1),(2,3)],fun _ => 0,by
    intro e h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl | rfl <;> decide⟩

private theorem no_copy_neighbor : ∀ u v : Fin 4,
    (let es : Edges 4 := [(0,1),(2,3)]; (u,v)∈es ∨ (v,u)∈es) →
    v.val=(if u.val%2=0 then u.val+1 else u.val-1) := by decide

private theorem no_copy_color : ∀ u v : Fin 4,
    (let es : Edges 4 := [(0,1),(2,3)]; (u,v)∈es ∨ (v,u)∈es) →
    decide (u.val%2=1)≠decide (v.val%2=1) := by decide

private theorem no_copy_core (v : Vertex noCopyMatching) : ∃ u,v=.inl u := by
  cases v with
  | inl u => exact ⟨u,rfl⟩
  | inr s => exact Fin.elim0 s.2

theorem zero_copy_wrong_decision (mode : Mode) :
    (∃ w,accepts noCopyMatching mode 1 w) ∧ ¬∃ w,covers noCopyMatching.edges w ∧ selectedCount w≤1 := by
  have residual : acceptsGraph noCopyMatching mode (fun _ => false) := by
    cases mode
    · apply degree_one_forest _ _ (symmetric noCopyMatching)
      intro v a b _ _ _ va vb
      obtain ⟨u,rfl⟩ := no_copy_core v
      obtain ⟨x,rfl⟩ := no_copy_core a
      obtain ⟨y,rfl⟩ := no_copy_core b
      exact congrArg Sum.inl (Fin.ext ((no_copy_neighbor u x va).trans (no_copy_neighbor u y vb).symm))
    · refine ⟨(fun v => match v with | .inl u => decide (u.val%2=1) | .inr _ => false),?_⟩
      intro a b _ _ link
      obtain ⟨u,rfl⟩ := no_copy_core a
      obtain ⟨v,rfl⟩ := no_copy_core b
      exact no_copy_color u v link
  refine ⟨⟨fun _ => false, residual, by decide⟩,?_⟩
  intro ⟨w,cover,bound⟩
  have first := cover (0,1) (by simp [noCopyMatching])
  have second := cover (2,3) (by simp [noCopyMatching])
  change (w 0 || w 1)=true at first
  change (w 2 || w 3)=true at second
  change (([0,1,2,3] : List (Fin 4)).filter w).length≤1 at bound
  cases a : w 0 <;> cases b : w 1 <;> cases c : w 2 <;> cases d : w 3 <;>
    simp [a,b,c,d] at first second bound

end NPFormal.DeletionFan
