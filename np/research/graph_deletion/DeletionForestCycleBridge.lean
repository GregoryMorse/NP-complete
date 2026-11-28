import DeletionCycleIncidence
import DeletionCycleAttach
import DeletionForestReach
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionForestCycleBridge
open DeletionCycleSearch DeletionCycleGraph DeletionWalkWords DeletionSimpleCycle DeletionCycleIncidence
open DeletionCycleMasks (residual hit_iff)
open DeletionForestValidity (Endpoints eraseEdge Forest Live)

def withoutEdge {n m : Nat} (out : Neighbors n m) (a b : Fin n) : Neighbors n m :=
  fun i => (out i).filter fun h => !decide ((i=a ∧ h.1=b) ∨ (i=b ∧ h.1=a))

theorem omit_mem {n m : Nat} (out : Neighbors n m) (a b i : Fin n) (h : Hop n m) :
    h∈withoutEdge out a b i ↔ h∈out i ∧ ¬Endpoints a b i h.1 := by
  simp only [withoutEdge,List.mem_filter,Bool.not_eq_true',decide_eq_false_iff_not,Endpoints]

theorem avoids_start {n m : Nat} {out : Neighbors n m} {i j : Fin n} {xs : List (Hop n m)}
    (path : Trail out i xs j) (a b : Fin n) (start : i≠a) (rest : ∀ h∈xs,h.1≠a) :
    Trail (withoutEdge out a b) i xs j := by
  induction path with
  | nil i => exact Trail.nil i
  | @step i j h tail edge travel ih =>
    have safe := rest h List.mem_cons_self
    have kept : ¬Endpoints a b i h.1 := fun hit => hit.elim (fun same => start same.1) (fun same => safe same.2)
    exact Trail.step ((omit_mem out a b i h).mpr ⟨edge,kept⟩)
      (ih safe (fun k found => rest k (List.mem_cons_of_mem h found)))

theorem body_avoids_closing {n m : Nat} {out : Neighbors n m} {a b : Fin n} {xs : List (Hop n m)}
    (path : Trail out a xs b) (length : 2≤xs.length) (simple : (a::xs.map Prod.fst).Nodup) :
    Trail (withoutEdge out a b) a xs b := by
  have empty : xs≠[] := by intro h; simp [h] at length
  have last := end_mem path empty
  have diff : b≠a := fun equal => (List.nodup_cons.mp simple).1 (equal ▸ last)
  cases path with
  | nil => simp at length
  | @step a b h rest head tail =>
    obtain ⟨absent,distinct⟩ := List.nodup_cons.mp simple
    have notEnd : h.1≠b := by
      intro eq
      have body : rest≠[] := by intro done; simp [done] at length
      exact (List.nodup_cons.mp distinct).1 (eq ▸ end_mem tail body)
    have kept : ¬Endpoints a b a h.1 := fun hit =>
      hit.elim (fun next => notEnd next.2) (fun prev => diff prev.1.symm)
    have targets (q : Hop n m) (member : q∈h::rest) : q.1≠a := by
      intro same
      exact absent (List.mem_map.mpr ⟨q,member,same⟩)
    exact Trail.step ((omit_mem out a b a h).mpr ⟨head,kept⟩)
      (avoids_start tail a b (targets h List.mem_cons_self) (fun q mem => targets q (List.mem_cons_of_mem h mem)))

theorem bypass_length {n m : Nat} {out : Neighbors n m} {a b : Fin n} {xs : List (Hop n m)}
    (distinct : a≠b) (path : Trail (withoutEdge out a b) a xs b) : 2≤xs.length := by
  cases path with
  | nil => exact (distinct rfl).elim
  | @step a b h rest first tail =>
    by_cases single : rest=[]
    · subst rest
      cases tail
      exact ((omit_mem out a h.1 a h).mp first).2 (Or.inl ⟨rfl,rfl⟩) |>.elim
    · have more := List.length_pos_iff.mpr single
      simp only [List.length_cons]
      omega

theorem cycle_from_bypass {n m : Nat} {out : Neighbors n m} {a b : Fin n} (distinct : a≠b)
    (back : ∃ j,(a,j)∈out b) (detour : ∃ xs,Trail (withoutEdge out a b) a xs b) :
    Rooted out (qualified .forest) := by
  obtain ⟨xs,path,simple⟩ := simple_path detour
  obtain ⟨j,closing⟩ := back
  have len := bypass_length distinct path
  have body := map_neighbors (fun i h present => (omit_mem out a b i h).mp present |>.1) path
  let all := xs++[(a,j)]
  have closed : Trail out a all a := append body (Trail.step closing (Trail.nil _))
  have distinctEnds : (all.map Prod.fst).Nodup := by
    have swap : (a::xs.map Prod.fst).Perm (xs.map Prod.fst++[a]) :=
      List.perm_append_comm (l₁:=[a]) (l₂:=xs.map Prod.fst)
    simpa only [all,List.map_append,List.map_cons,List.map_nil] using swap.nodup_iff.mp simple
  have enough : qualified .forest all.length := by
    simp [all,qualified,directed,List.length_append]
    omega
  exact anchor_simple _ closed (by simp [all]) enough distinctEnds

theorem residual_link {n : Nat} (es : Edges n) (w : Fin n → Bool) (a b : Fin n) :
    (∃ j,(b,j)∈residual (adjacency .forest es) .forest w a) ↔ Live es w a b :=
  undirected_link .forest es rfl w a b

theorem forest {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (w : Fin n → Bool) :
    DeletionCycleCNF.HitsCycles .forest es w ↔ Forest (Live es w) := by
  refine (hit_iff .forest es w).trans ?_
  let out := residual (adjacency .forest es) .forest w
  have symm (a b : Fin n) : Live es w a b → Live es w b a :=
    fun ⟨edge,x,y⟩ => ⟨edge.symm,y,x⟩
  constructor
  · intro noCycle a b linked path
    have different : a≠b := by
      intro same
      subst b
      exact distinct a (linked.1.elim id id)
    have rawPath : DeletionBidirectedView.Walk (eraseEdge (Live es w) a b) (fun _ => false) a b :=
      path.elim (fun same => (different same).elim) id
    have labels (i j : Fin n) (edge : eraseEdge (Live es w) a b i j) : ∃ k,(j,k)∈withoutEdge out a b i := by
      obtain ⟨k,there⟩ := (residual_link es w i j).mpr edge.1
      exact ⟨k,(omit_mem out a b i (j,k)).mpr ⟨there,edge.2⟩⟩
    obtain ⟨xs,trail,_⟩ := walk_to_trail (fun i j edge _ _ => labels i j edge) rawPath
    exact noCycle (cycle_from_bypass different ((residual_link es w b a).mpr (symm a b linked)) ⟨xs,trail⟩)
  · rintro bridge ⟨p,h,valid,closing,back,qualifiedSize⟩
    let a := p.anchor
    let b := tip p
    have backLive : Live es w b h.1 := (residual_link es w b h.1).mp ⟨h.2,closing⟩
    have closes : Live es w b p.anchor := back ▸ backLive
    have reverseEdge : Live es w a b := symm b a closes
    have trace : Trail out a p.hops.reverse b := (reverse_chain out a p.hops).mp valid.1
    have long : 2≤p.hops.reverse.length := by
      have minLength : 3≤p.hops.length+1 := qualifiedSize.1
      simp only [List.length_reverse]
      omega
    have simple : (a::p.hops.reverse.map Prod.fst).Nodup := by
      rw [List.map_reverse]
      exact ((List.reverse_perm _).cons a).nodup_iff.mpr (DeletionCycleGraph.vertices_nodup valid)
    have stays := body_avoids_closing trace long simple
    have forget (i : Fin n) (hop : Hop n es.length) (present : hop∈withoutEdge out a b i) :
        eraseEdge (Live es w) a b i hop.1 := by
      obtain ⟨edge,guard⟩ := (omit_mem out a b i hop).mp present
      exact ⟨(residual_link es w i hop.1).mp ⟨hop.2,edge⟩,guard⟩
    have detour := trail_to_walk (fun i hop present => ⟨forget i hop present,rfl,rfl⟩) stays
      (by omega : 0<p.hops.reverse.length)
    exact bridge a b reverseEdge (Or.inr detour)

def witnesses {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (k : Nat)
    (mode : DeletionReachBudget.Mode) (narrow : Bool) {groups : DeletionCyclePrune.Rows n}
    (ready : DeletionCycleCNF.cycleRows .forest es=some groups) :
    WitnessEquiv (DeletionForestReach.Source es k)
      (Solutions satProblem (DeletionCycleAttach.build groups k mode narrow)) :=
  (withBudget k (fun w => (forest es distinct w).symm)).trans
    (DeletionCycleAttach.witnesses .forest es k mode narrow ready)

def transport {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (ordered : DeletionForestValidity.Ordered es)
    (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) {groups : DeletionCyclePrune.Rows n}
    (ready : DeletionCycleCNF.cycleRows .forest es=some groups) :
    WitnessEquiv (Solutions satProblem (DeletionForestReach.output es k mode narrow))
      (Solutions satProblem (DeletionCycleAttach.build groups k mode narrow)) :=
  (DeletionForestReach.witnesses es k mode narrow ordered).symm.trans (witnesses es distinct k mode narrow ready)

end NPFormal.DeletionForestCycleBridge
