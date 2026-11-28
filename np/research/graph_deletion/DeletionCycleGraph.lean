import DeletionCycleSearch
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCycleGraph
open DeletionCycleSearch

abbrev Edges (n : Nat) := List (Fin n × Fin n)

def neighbor {n : Nat} (kind : Kind) (es : Edges n) (i : Fin n) (j : Fin es.length) :
    Option (Hop n es.length) :=
  let e := es.get j
  if e.1=i then some (e.2,j)
  else if directed kind=false ∧ e.2=i then some (e.1,j) else none

def adjacency {n : Nat} (kind : Kind) (es : Edges n) : Neighbors n es.length :=
  fun i => (List.finRange es.length).filterMap (neighbor kind es i)

theorem directed_target {n : Nat} (es : Edges n) (a : Fin n) (h : Hop n es.length)
    (edge : h∈adjacency .directedArc es a) : (es.get h.2).2=h.1 := by
  obtain ⟨j,_,found⟩ := List.mem_filterMap.mp edge
  unfold neighbor at found
  dsimp only [directed] at found
  split at found
  · have same := Option.some.inj found
    have id := congrArg Prod.snd same
    have endpoint := congrArg Prod.fst same
    exact id ▸ endpoint
  · simp at found

theorem targets_of_chain {n m : Nat} {out : Neighbors n m} {a : Fin n} {hops : List (Hop n m)}
    (walk : chain out a hops) (target : Fin m → Fin n)
    (preserves : ∀ i h,h∈out i → target h.2=h.1) :
    ∀ h∈hops,target h.2=h.1 := by
  induction hops with
  | nil => simp
  | cons h rest ih =>
    intro j member
    rcases List.mem_cons.mp member with rfl | later
    · exact preserves _ _ walk.1
    · exact ih walk.2 j later

theorem vertices_nodup {n m : Nat} {out : Neighbors n m} {p : Prefix n m} (ok : Good out p) :
    (p.anchor::p.hops.map Prod.fst).Nodup := by
  apply List.nodup_cons.mpr
  refine ⟨?_,ok.2.1⟩
  intro present
  obtain ⟨hop,member,id⟩ := List.mem_map.mp present
  have bad := ok.2.2 hop member
  rw [id] at bad
  exact Fin.lt_irrefl _ bad

theorem arcs_nodup {n : Nat} (es : Edges n) {p : Prefix n es.length} {h : Hop n es.length}
    (ok : Good (adjacency .directedArc es) p) (edge : h∈adjacency .directedArc es (tip p))
    (closing : h.1=p.anchor) : (h.2::p.hops.map Prod.snd).Nodup := by
  let target (i : Fin es.length) := (es.get i).2
  have preserve := targets_of_chain ok.1 target (directed_target es)
  have same : (h.2::p.hops.map Prod.snd).map target=p.anchor::p.hops.map Prod.fst := by
    simp only [List.map_cons,List.map_map]
    rw [show target h.2=h.1 from directed_target es _ _ edge,closing]
    congr 1
    exact List.map_congr_left preserve
  have mapped : ((h.2::p.hops.map Prod.snd).map target).Nodup := same.symm ▸ vertices_nodup ok
  exact (List.pairwise_map.mp mapped).imp (fun h equal => h (congrArg target equal))

theorem eligible_nodup {n : Nat} (es : Edges n) (kind : Kind) (r : List (Fin (slots n es.length kind)))
    (real : Eligible (adjacency kind es) kind r) : r.Nodup := by
  obtain ⟨p,h,walk,edge,closed,_,rfl⟩ := real
  apply ((List.mergeSort_perm _ _).nodup_iff).mpr
  cases kind
  · exact vertices_nodup walk
  · exact arcs_nodup es walk edge closed
  · exact vertices_nodup walk
  · exact vertices_nodup walk

def limit (n m : Nat) : Nat := max 64 (4*(n+m+1)^2)

def rawRows {n : Nat} (kind : Kind) (es : Edges n) : Option (List (List (Fin (slots n es.length kind)))) :=
  enumerate (adjacency kind es) kind (limit n es.length)

theorem raw_complete {n : Nat} (kind : Kind) (es : Edges n) {rs : List (List (Fin (slots n es.length kind)))}
    (finished : rawRows kind es=some rs) (r : List (Fin (slots n es.length kind))) :
    r∈rs ↔ Eligible (adjacency kind es) kind r :=
  complete (adjacency kind es) kind finished r

end NPFormal.DeletionCycleGraph
