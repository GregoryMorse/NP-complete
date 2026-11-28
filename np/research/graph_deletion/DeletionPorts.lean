import DeletionFan
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPorts
open TightCoverBudget
open DeletionFan (Fan edge edge_member missedEdges missed_edges_length)

abbrev Direction {n : Nat} (p : Fan n) := Fin p.edges.length × Bool
abbrev Detour {n : Nat} (p : Fan n) := Σ side : Direction p, Fin (p.width side.1-1)

inductive Vertex {n : Nat} (p : Fan n) where
  | entry (v : Fin n)
  | exit (v : Fin n)
  | detour (path : Detour p)

inductive Arc {n : Nat} (p : Fan n) where
  | internal (v : Fin n)
  | direct (side : Direction p)
  | first (path : Detour p)
  | last (path : Detour p)

def origin {n : Nat} (p : Fan n) (side : Direction p) : Fin n :=
  if side.2 then (edge p side.1).2 else (edge p side.1).1

def destination {n : Nat} (p : Fan n) (side : Direction p) : Fin n :=
  if side.2 then (edge p side.1).1 else (edge p side.1).2

def start {n : Nat} {p : Fan n} : Arc p → Vertex p
  | .internal v => .entry v
  | .direct side => .exit (origin p side)
  | .first path => .exit (origin p path.1)
  | .last path => .detour path

def finish {n : Nat} {p : Fan n} : Arc p → Vertex p
  | .internal v => .exit v
  | .direct side => .entry (destination p side)
  | .first path => .detour path
  | .last path => .entry (destination p path.1)

inductive Walk {n : Nat} (p : Fan n) (w : Arc p → Bool) : Vertex p → Vertex p → Prop where
  | single (a : Arc p) (retained : w a=false) : Walk p w (start a) (finish a)
  | append {a b c : Vertex p} : Walk p w a b → Walk p w b c → Walk p w a c

def DAG {n : Nat} (p : Fan n) (w : Arc p → Bool) : Prop := ∀ v,¬Walk p w v v

def coreMask {n : Nat} {p : Fan n} (w : Arc p → Bool) (v : Fin n) : Bool := w (.internal v)

def rank {n : Nat} {p : Fan n} (w : Arc p → Bool) : Vertex p → Nat
  | .entry v => if coreMask w v then 5 else 2
  | .exit v => if coreMask w v then 0 else 3
  | .detour path => if coreMask w (origin p path.1) then 1 else 4

theorem covered_direction {n : Nat} (p : Fan n) (w : Arc p → Bool) (h : covers p.edges (coreMask w))
    (side : Direction p) : (coreMask w (origin p side) || coreMask w (destination p side))=true := by
  obtain ⟨e,rev⟩ := side
  have meets := h (edge p e) (edge_member p e)
  cases rev <;> simpa [origin,destination,Bool.or_comm] using meets

theorem rank_increases {n : Nat} (p : Fan n) (w : Arc p → Bool) (h : covers p.edges (coreMask w))
    (a : Arc p) (retained : w a=false) : rank w (start a)<rank w (finish a) := by
  cases a with
  | internal v => simp [start,finish,rank,coreMask,retained]
  | direct side =>
    have covered := covered_direction p w h side
    cases hu : coreMask w (origin p side) <;> cases hv : coreMask w (destination p side) <;>
      simp [start,finish,rank,hu,hv] at covered ⊢
  | first path =>
    cases hu : coreMask w (origin p path.1) <;> simp [start,finish,rank,hu]
  | last path =>
    have covered := covered_direction p w h path.1
    cases hu : coreMask w (origin p path.1) <;> cases hv : coreMask w (destination p path.1) <;>
      simp [start,finish,rank,hu,hv] at covered ⊢

theorem ranked_DAG {n : Nat} (p : Fan n) (w : Arc p → Bool) (height : Vertex p → Nat)
    (increases : ∀ a,w a=false → height (start a)<height (finish a)) : DAG p w := by
  have rankWalk : ∀ {a b},Walk p w a b → height a<height b := by
    intro a b path
    induction path with
    | single arc retained => exact increases arc retained
    | append l r hl hr => exact Nat.lt_trans hl hr
  intro v cycle
  exact Nat.lt_irrefl _ (rankWalk cycle)

theorem cover_DAG {n : Nat} (p : Fan n) (w : Arc p → Bool) (h : covers p.edges (coreMask w)) : DAG p w :=
  ranked_DAG p w (rank w) (rank_increases p w h)

def hasPath {n : Nat} (p : Fan n) (w : Arc p → Bool) (side : Direction p) : Bool :=
  !(w (.direct side)) || (List.finRange (p.width side.1-1)).any
    (fun j => !(w (.first ⟨side,j⟩)) && !(w (.last ⟨side,j⟩)))

theorem surviving_walk {n : Nat} (p : Fan n) (w : Arc p → Bool) (side : Direction p)
    (survives : hasPath p w side=true) :
    Walk p w (.exit (origin p side)) (.entry (destination p side)) := by
  rcases Bool.or_eq_true_iff.mp survives with direct | passes
  · exact Walk.single (.direct side) (by simpa using direct)
  · obtain ⟨j,_,both⟩ := List.any_eq_true.mp passes
    have present : w (.first ⟨side,j⟩)=false ∧ w (.last ⟨side,j⟩)=false := by
      simpa using both
    exact Walk.append (Walk.single (.first ⟨side,j⟩) present.1) (Walk.single (.last ⟨side,j⟩) present.2)

theorem uncovered_cycle {n : Nat} (p : Fan n) (w : Arc p → Bool) (i : Fin p.edges.length)
    (a : coreMask w (edge p i).1=false) (b : coreMask w (edge p i).2=false)
    (forward : hasPath p w (i,false)=true) (reverse : hasPath p w (i,true)=true) : ¬DAG p w := by
  intro acyclic
  have go := surviving_walk p w (i,false) forward
  have back := surviving_walk p w (i,true) reverse
  have s := Walk.single (p := p) (w := w) (.internal (edge p i).1) a
  have t := Walk.single (p := p) (w := w) (.internal (edge p i).2) b
  exact acyclic _ (Walk.append s (Walk.append go (Walk.append t back)))

def chargedSide {n : Nat} (p : Fan n) (w : Arc p → Bool) (i : Fin p.edges.length) : Direction p :=
  (i,hasPath p w (i,false))

theorem charged_side_blocked {n : Nat} (p : Fan n) (w : Arc p → Bool) (i : Fin p.edges.length)
    (acyclic : DAG p w) (a : coreMask w (edge p i).1=false) (b : coreMask w (edge p i).2=false) :
    hasPath p w (chargedSide p w i)=false := by
  cases fwd : hasPath p w (i,false)
  · simp [chargedSide,fwd]
  · cases rev : hasPath p w (i,true)
    · simp [chargedSide,fwd,rev]
    · exact False.elim (uncovered_cycle p w i a b fwd rev acyclic)

def directions {n : Nat} (p : Fan n) : List (Direction p) :=
  (List.finRange p.edges.length).flatMap (fun i => [(i,false),(i,true)])

theorem direction_member {n : Nat} (p : Fan n) (side : Direction p) : side∈directions p := by
  obtain ⟨i,rev⟩ := side
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_finRange _,?_⟩
  cases rev <;> simp

def connectors {n : Nat} (p : Fan n) (side : Direction p) : List (Arc p) :=
  .direct side :: (List.finRange (p.width side.1-1)).flatMap
    (fun j => [.first ⟨side,j⟩,.last ⟨side,j⟩])

def auxiliary {n : Nat} (p : Fan n) : List (Arc p) := (directions p).flatMap (connectors p)

def deletedAux {n : Nat} (p : Fan n) (w : Arc p → Bool) : List (Arc p) := (auxiliary p).filter w

def cutPath {n : Nat} {p : Fan n} (w : Arc p → Bool) (path : Detour p) : Arc p :=
  if w (.first path) then .first path else .last path

theorem choice_deleted {n : Nat} (p : Fan n) (w : Arc p → Bool) (side : Direction p)
    (blocked : hasPath p w side=false) (j : Fin (p.width side.1-1)) : w (cutPath w ⟨side,j⟩)=true := by
  cases first : w (.first ⟨side,j⟩)
  · cases last : w (.last ⟨side,j⟩)
    · have found : hasPath p w side=true := by
        apply Bool.or_eq_true_iff.mpr
        apply Or.inr
        exact List.any_eq_true.mpr ⟨j,List.mem_finRange _,by simp [first,last]⟩
      rw [blocked] at found
      contradiction
    · simp [cutPath,first,last]
  · simp [cutPath,first]

def payments {n : Nat} (p : Fan n) (w : Arc p → Bool) (side : Direction p) : List (Arc p) :=
  .direct side :: (List.finRange (p.width side.1-1)).map (fun j => cutPath w ⟨side,j⟩)

theorem payment_width {n : Nat} (p : Fan n) (w : Arc p → Bool) (side : Direction p) (positive : 1≤p.width side.1) :
    (payments p w side).length=p.width side.1 := by
  simp [payments,Nat.sub_add_cancel positive]

theorem payment_selected {n : Nat} (p : Fan n) (w : Arc p → Bool) (side : Direction p)
    (blocked : hasPath p w side=false) (a : Arc p) (member : a∈payments p w side) : a∈deletedAux p w := by
  have included : a∈connectors p side := by
    rcases List.mem_cons.mp member with rfl | other
    · exact List.mem_cons_self
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨j,List.mem_finRange _,?_⟩
      cases h : w (.first ⟨side,j⟩) <;> simp [cutPath,h]
  have selected : w a=true := by
    rcases List.mem_cons.mp member with rfl | other
    · cases v : w (.direct side)
      · simp [hasPath,v] at blocked
      · rfl
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
      exact choice_deleted p w side blocked j
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨side,direction_member p side,included⟩,selected⟩

def arcEdge {n : Nat} {p : Fan n} : Arc p → Option (Fin p.edges.length)
  | .internal _ => none
  | .direct side => some side.1
  | .first path | .last path => some path.1.1

def detourIndex {n : Nat} {p : Fan n} : Arc p → Option Nat
  | .internal _ | .direct _ => none
  | .first path | .last path => some path.2.val

theorem payment_edge {n : Nat} (p : Fan n) (w : Arc p → Bool) (side : Direction p) (a : Arc p)
    (member : a∈payments p w side) : arcEdge a=some side.1 := by
  rcases List.mem_cons.mp member with rfl | other
  · rfl
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp other
    cases h : w (.first ⟨side,j⟩) <;> simp [cutPath,h,arcEdge]

theorem payment_nodup {n : Nat} (p : Fan n) (w : Arc p → Bool) (side : Direction p) :
    (payments p w side).Nodup := by
  have slot (j : Fin (p.width side.1-1)) : detourIndex (cutPath w ⟨side,j⟩)=some j.val := by
    cases h : w (.first ⟨side,j⟩) <;> simp [cutPath,h,detourIndex]
  unfold payments
  apply List.nodup_cons.mpr
  constructor
  · intro firstIn
    obtain ⟨j,_,eq⟩ := List.mem_map.mp firstIn
    have same := congrArg detourIndex eq
    rw [slot] at same
    contradiction
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply (List.nodup_finRange _).imp
    intro a b distinct eq
    have same := congrArg detourIndex eq
    rw [slot,slot] at same
    exact distinct (Fin.ext (Option.some.inj same))

theorem distinct_payments {n : Nat} (p : Fan n) (w : Arc p → Bool) (ids : List (Fin p.edges.length))
    (distinct : ids.Nodup) : (ids.flatMap (fun i => payments p w (chargedSide p w i))).Nodup := by
  induction ids with
  | nil => simp
  | cons i tail ih =>
    obtain ⟨notThere,tailDistinct⟩ := List.nodup_cons.mp distinct
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨payment_nodup p w _,ih tailDistinct,?_⟩
    intro a inFirst b inRest same
    obtain ⟨j,inTail,inBundle⟩ := List.mem_flatMap.mp inRest
    have left : arcEdge a=some i := payment_edge p w _ a inFirst
    have right : arcEdge b=some j := payment_edge p w _ b inBundle
    rw [same,right] at left
    exact notThere (Option.some.inj left ▸ inTail)

theorem weighted_charges {n : Nat} (p : Fan n) (w : Arc p → Bool) (acyclic : DAG p w)
    (positive : ∀ i,1≤p.width i) :
    ((missedEdges p (coreMask w)).map p.width).sum≤(deletedAux p w).length := by
  let missed := missedEdges p (coreMask w)
  let bundles := missed.map (fun i => payments p w (chargedSide p w i))
  have disjoint : bundles.flatten.Nodup := by
    change ((missed.map (fun i => payments p w (chargedSide p w i))).flatten).Nodup
    rw [← List.flatMap_def]
    exact distinct_payments p w missed ((List.nodup_finRange _).filter _)
  have paid : ∀ es∈bundles,∀ a∈es,a∈deletedAux p w := by
    intro es member a inBundle
    obtain ⟨i,bad,rfl⟩ := List.mem_map.mp member
    have uncovered := (List.mem_filter.mp bad).2
    have ends : coreMask w (edge p i).1=false ∧ coreMask w (edge p i).2=false := by
      simpa using uncovered
    exact payment_selected p w _ (charged_side_blocked p w i acyclic ends.1 ends.2) a inBundle
  have same : (fun i => (payments p w (chargedSide p w i)).length)=p.width := by
    funext i
    exact payment_width _ _ _ (positive i)
  simpa only [bundles,List.map_map,Function.comp_def,same]
    using private_charge_sum bundles (deletedAux p w) disjoint paid

theorem accepted_charges {n : Nat} (p : Fan n) (w : Arc p → Bool) (acyclic : DAG p w)
    (quota : Nat) (positive : ∀ i,1≤p.width i) (width : ∀ i,quota≤p.width i) :
    quota*(uncovered p.edges (coreMask w)).length≤(deletedAux p w).length := by
  rw [← missed_edges_length p (coreMask w)]
  exact Nat.le_trans (minimum_payment_sum _ p.width quota (fun i _ => width i))
    (weighted_charges p w acyclic positive)

def accepts {n : Nat} (p : Fan n) (budget : Nat) (w : Arc p → Bool) : Prop :=
  DAG p w ∧ selectedCount (coreMask w)+(deletedAux p w).length≤budget

def extend {n : Nat} {p : Fan n} (core : Fin n → Bool) : Arc p → Bool
  | .internal v => core v
  | .direct _ | .first _ | .last _ => false

theorem extension_aux_empty {n : Nat} (p : Fan n) (w : Fin n → Bool) : deletedAux p (extend w)=[] := by
  apply List.filter_eq_nil_iff.mpr
  intro a member
  obtain ⟨side,_,connector⟩ := List.mem_flatMap.mp member
  rcases List.mem_cons.mp connector with rfl | detours
  · simp [extend]
  · obtain ⟨j,_,chosen⟩ := List.mem_flatMap.mp detours
    simp only [List.mem_cons,List.not_mem_nil,or_false] at chosen
    rcases chosen with rfl | rfl <;> simp [extend]

theorem extend_cover {n : Nat} (p : Fan n) (k : Nat) (w : Fin n → Bool)
    (valid : covers p.edges w) (bound : selectedCount w≤k) : accepts p k (extend w) := by
  refine ⟨cover_DAG p (extend w) valid,?_⟩
  change selectedCount w+(deletedAux p (extend w)).length≤k
  simpa [extension_aux_empty] using bound

theorem core_restrict {n : Nat} {p : Fan n} (w : Fin n → Bool) : coreMask (extend (p := p) w)=w := rfl

theorem no_aux_cut {n : Nat} (p : Fan n) (w : Arc p → Bool) (empty : (deletedAux p w).length=0)
    (a : Arc p) (aux : a∈auxiliary p) : w a=false := by
  cases h : w a
  · rfl
  · have member : a∈deletedAux p w := List.mem_filter.mpr ⟨aux,h⟩
    have positive := List.length_pos_of_mem member
    omega

theorem extend_restrict {n : Nat} (p : Fan n) (w : Arc p → Bool) (empty : (deletedAux p w).length=0) :
    extend (coreMask w)=w := by
  have none := no_aux_cut p w empty
  funext a
  cases a with
  | internal v => rfl
  | direct side =>
    exact (none _ (List.mem_flatMap.mpr ⟨side,direction_member p side,List.mem_cons_self⟩)).symm
  | first path =>
    refine (none _ (List.mem_flatMap.mpr ⟨path.1,direction_member p _,List.mem_cons_of_mem _ ?_⟩)).symm
    exact List.mem_flatMap.mpr ⟨path.2,List.mem_finRange _,by simp⟩
  | last path =>
    refine (none _ (List.mem_flatMap.mpr ⟨path.1,direction_member p _,List.mem_cons_of_mem _ ?_⟩)).symm
    exact List.mem_flatMap.mpr ⟨path.2,List.mem_finRange _,by simp⟩

theorem exact_witnesses {n : Nat} (p : Fan n) (k : Nat) (w : Arc p → Bool)
    (lower : ∀ x,covers p.edges x → k≤selectedCount x) (positive : ∀ i,1≤p.width i)
    (twice : k=0 ∨ ∀ i,2≤p.width i) :
    accepts p k w ↔ covers p.edges (coreMask w) ∧ selectedCount (coreMask w)=k ∧ w=extend (coreMask w) := by
  constructor
  · intro ⟨acyclic,spend⟩
    have charge : (uncovered p.edges (coreMask w)).length≤(deletedAux p w).length := by
      simpa only [Nat.one_mul] using accepted_charges p w acyclic 1 positive positive
    obtain ⟨cover,tight,empty⟩ := exact_core p.edges (coreMask w) k _ lower charge
      (twice.imp_right (accepted_charges p w acyclic 2 positive)) spend
    exact ⟨cover,tight,(extend_restrict p w empty).symm⟩
  · intro ⟨cover,tight,same⟩
    exact same ▸ extend_cover p k (coreMask w) cover (Nat.le_of_eq tight)

theorem decision {n : Nat} (p : Fan n) (k : Nat) (positive : ∀ i,1≤p.width i) :
    (∃ w,accepts p k w) ↔ ∃ core,covers p.edges core ∧ selectedCount core≤k := by
  constructor
  · intro ⟨w,acyclic,within⟩
    have charge : (uncovered p.edges (coreMask w)).length≤(deletedAux p w).length := by
      simpa only [Nat.one_mul] using accepted_charges p w acyclic 1 positive positive
    exact ⟨repair p.edges (coreMask w),decision_repair p.edges (coreMask w) k _ charge within⟩
  · intro ⟨core,cover,within⟩
    exact ⟨extend core,extend_cover p k core cover within⟩

def detourVertices {n : Nat} (p : Fan n) (side : Direction p) : List (Vertex p) :=
  (List.finRange (p.width side.1-1)).map (fun j => .detour ⟨side,j⟩)

def emittedVertices {n : Nat} (p : Fan n) : List (Vertex p) :=
  ((List.finRange n).flatMap (fun v => [.entry v,.exit v])) ++ (directions p).flatMap (detourVertices p)

def emittedArcs {n : Nat} (p : Fan n) : List (Arc p) :=
  (List.finRange n).map Arc.internal ++ auxiliary p

def emittedEdges {n : Nat} (p : Fan n) : List (Vertex p × Vertex p) :=
  (emittedArcs p).map (fun a => (start a,finish a))

theorem direction_size {n : Nat} (p : Fan n) {α : Type} (f : Direction p → List α) :
    ((directions p).flatMap f).length =
      ((List.finRange p.edges.length).map (fun i => (f (i,false)).length+(f (i,true)).length)).sum := by
  unfold directions
  generalize List.finRange p.edges.length=ids
  induction ids with
  | nil => rfl
  | cons i tail ih => simp [List.flatMap_cons,List.flatMap_append,ih,Nat.add_assoc]

theorem two_slots_size {α β : Type} (xs : List α) (left right : α → β) :
    (xs.flatMap (fun x => [left x,right x])).length=2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x tail ih => simp [List.flatMap_cons,ih,Nat.mul_succ] <;> omega

theorem connector_size {n : Nat} (p : Fan n) (side : Direction p) :
    (connectors p side).length=1+2*(p.width side.1-1) := by
  unfold connectors
  rw [List.length_cons,two_slots_size,List.length_finRange]
  omega

def detourSum {n : Nat} (p : Fan n) : Nat := ((List.finRange p.edges.length).map (fun i => p.width i-1)).sum

theorem emitted_sizes {n : Nat} (p : Fan n) :
    (emittedVertices p).length=2*n+2*detourSum p ∧
    (emittedEdges p).length=n+2*p.edges.length+4*detourSum p := by
  have vertexSum (ids : List (Fin p.edges.length)) :
      (ids.map (fun i => (p.width i-1)+(p.width i-1))).sum=2*(ids.map (fun i => p.width i-1)).sum := by
    induction ids with
    | nil => rfl
    | cons i tail ih => simp [ih] <;> omega
  have arcSum (ids : List (Fin p.edges.length)) :
      (ids.map (fun i => (1+2*(p.width i-1))+(1+2*(p.width i-1)))).sum=
         2*ids.length+4*(ids.map (fun i => p.width i-1)).sum := by
    induction ids with
    | nil => rfl
    | cons i tail ih => simp [ih,Nat.mul_succ] <;> omega
  constructor
  · unfold emittedVertices
    rw [List.length_append,two_slots_size,List.length_finRange,direction_size]
    simp only [detourVertices,List.length_map,List.length_finRange,vertexSum,detourSum]
  · unfold emittedEdges emittedArcs auxiliary
    rw [List.length_map,List.length_append,List.length_map,List.length_finRange,direction_size]
    simp only [connector_size,arcSum,List.length_finRange,detourSum] <;> omega

end NPFormal.DeletionPorts
