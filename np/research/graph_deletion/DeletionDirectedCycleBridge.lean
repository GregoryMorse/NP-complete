import DeletionCycleIncidence
import DeletionCycleAttach
import DeletionDirectedReach
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionDirectedCycleBridge
open DeletionCycleSearch DeletionCycleGraph DeletionWalkWords DeletionSimpleCycle
open DeletionCycleMasks (residual retained_mem vertices arcs hit_iff)
open DeletionCycleIncidence
open DeletionBidirectedView (Acyclic Walk)
open DeletionDirectedInit (ArcPresent)

theorem rooted_directed {n m : Nat} (out : Neighbors n m) (kind : Kind)
    (dir : directed kind=true) (clean : Loopless out) :
    Rooted out (qualified kind) ↔ ClosedWith out (fun k => 0<k) := by
  constructor
  · rintro ⟨p,h,good,edge,back,_⟩
    exact closed_of_rooted out _ ⟨p,h,good,edge,back,Nat.succ_pos _⟩
  · intro closed
    obtain ⟨p,h,good,edge,back,_⟩ := rooted_of_closed out (fun k => 0<k) (fun _ h => h) positive_split closed
    have length := rooted_length clean edge back
    have notOdd : kind≠.odd := by
      intro impossible
      subst kind
      cases dir
    exact ⟨p,h,good,edge,back,by simp [qualified,dir,length,notOdd]⟩

theorem edge_survives_vertex {n : Nat} (es : Edges n) (w : Fin n → Bool) (a b : Fin n)
    (j : Fin es.length) :
    (b,j)∈residual (adjacency .directedVertex es) .directedVertex w a ↔
      es.get j=(a,b) ∧ w a=false ∧ w b=false := by
  unfold residual
  rw [retained_mem,adjacency_mem]
  simp [directed,vertices,arcs]

theorem edge_survives_arc {n : Nat} (es : Edges n) (w : Fin es.length → Bool) (a b : Fin n)
    (j : Fin es.length) :
    (b,j)∈residual (adjacency .directedArc es) .directedArc w a ↔ es.get j=(a,b) ∧ w j=false := by
  unfold residual
  rw [retained_mem,adjacency_mem]
  simp [directed,vertices,arcs]

theorem hits_acyclic {n : Nat} (kind : Kind) (es : Edges n) (dir : directed kind=true)
    (distinct : ∀ a : Fin n,(a,a)∉es) (w : Fin (slots n es.length kind) → Bool)
    (edge : Fin n → Fin n → Prop) (cut : Fin n → Bool)
    (labels : ∀ a b,edge a b → cut a=false → cut b=false → ∃ j,(b,j)∈residual (adjacency kind es) kind w a)
    (forget : ∀ a h,h∈residual (adjacency kind es) kind w a → edge a h.1 ∧ cut a=false ∧ cut h.1=false) :
    DeletionCycleCNF.HitsCycles kind es w ↔ Acyclic edge cut := by
  let live := residual (adjacency kind es) kind w
  have loopless : Loopless live := fun a h found =>
    no_loops kind es distinct a h ((retained_mem _ _ _ _ _).mp found).1
  rw [hit_iff,rooted_directed live kind dir loopless]
  constructor
  · intro cycleFree a cycle
    obtain ⟨word,path,nonempty⟩ := walk_to_trail labels cycle
    exact cycleFree ⟨a,word,path,nonempty⟩
  · rintro acyclic ⟨a,word,path,nonempty⟩
    exact acyclic a (trail_to_walk forget path nonempty)

theorem vertex {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (w : Fin n → Bool) :
    DeletionCycleCNF.HitsCycles .directedVertex es w ↔ Acyclic (fun a b => (a,b)∈es) w := by
  apply hits_acyclic .directedVertex es rfl distinct w
  · intro a b edge left right
    obtain ⟨i,eq⟩ := List.mem_iff_get.mp edge
    exact ⟨i,(edge_survives_vertex es w a b i).mpr ⟨eq,left,right⟩⟩
  · rintro a ⟨b,i⟩ linked
    obtain ⟨eq,left,right⟩ := (edge_survives_vertex es w a b i).mp linked
    exact ⟨List.mem_iff_get.mpr ⟨i,eq⟩,left,right⟩

theorem arc {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (w : Fin es.length → Bool) :
    DeletionCycleCNF.HitsCycles .directedArc es w ↔ Acyclic (ArcPresent es w) (fun _ => false) := by
  apply hits_acyclic .directedArc es rfl distinct w
  · rintro a b ⟨j,edge,live⟩ _ _
    exact ⟨j,(edge_survives_arc es w a b j).mpr ⟨edge,live⟩⟩
  · rintro a ⟨b,j⟩ linked
    obtain ⟨eq,live⟩ := (edge_survives_arc es w a b j).mp linked
    exact ⟨⟨j,eq,live⟩,rfl,rfl⟩

def vertexWitnesses {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (k : Nat)
    (mode : DeletionReachBudget.Mode) (narrow : Bool) {groups : DeletionCyclePrune.Rows n}
    (ready : DeletionCycleCNF.cycleRows .directedVertex es=some groups) :
    WitnessEquiv (DeletionDirectedReach.VertexSource es k)
      (Solutions satProblem (DeletionCycleAttach.build groups k mode narrow)) :=
  (withBudget k (fun w => (vertex es distinct w).symm)).trans
    (DeletionCycleAttach.witnesses .directedVertex es k mode narrow ready)

def arcWitnesses {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (k : Nat)
    (mode : DeletionReachBudget.Mode) (narrow : Bool) {groups : DeletionCyclePrune.Rows es.length}
    (ready : DeletionCycleCNF.cycleRows .directedArc es=some groups) :
    WitnessEquiv (DeletionDirectedReach.ArcSource es k)
      (Solutions satProblem (DeletionCycleAttach.build groups k mode narrow)) :=
  (withBudget k (fun w => (arc es distinct w).symm)).trans
    (DeletionCycleAttach.witnesses .directedArc es k mode narrow ready)

def vertexTransport {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (simple : es.Nodup)
    (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) {groups : DeletionCyclePrune.Rows n}
    (ready : DeletionCycleCNF.cycleRows .directedVertex es=some groups) :
    WitnessEquiv (Solutions satProblem (DeletionDirectedReach.vertexOutput es k mode narrow))
      (Solutions satProblem (DeletionCycleAttach.build groups k mode narrow)) :=
  (DeletionDirectedReach.vertexWitnesses es k mode narrow simple).symm.trans
    (vertexWitnesses es distinct k mode narrow ready)

def arcTransport {n : Nat} (es : Edges n) (distinct : ∀ a : Fin n,(a,a)∉es) (simple : es.Nodup)
    (k : Nat) (mode : DeletionReachBudget.Mode) (narrow : Bool) {groups : DeletionCyclePrune.Rows es.length}
    (ready : DeletionCycleCNF.cycleRows .directedArc es=some groups) :
    WitnessEquiv (Solutions satProblem (DeletionDirectedReach.arcOutput es k mode narrow))
      (Solutions satProblem (DeletionCycleAttach.build groups k mode narrow)) :=
  (DeletionDirectedReach.arcWitnesses es k mode narrow simple).symm.trans
    (arcWitnesses es distinct k mode narrow ready)

end NPFormal.DeletionDirectedCycleBridge
