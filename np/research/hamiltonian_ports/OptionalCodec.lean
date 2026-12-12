import OptionalTour
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OptionalTour
open PortTraversal PortGraph PortNumbering GuardedUniqueness PortSplice PortCodec

theorem inserted {V : Type} {a b : V} {xs : List V} (via : V → Option V)
    (mem : a ∈ xs) (viaAt : via a=some b) : Joined a b (PortSplice.insert via xs) := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem mem
  refine ⟨PortSplice.insert via before,PortSplice.insert via after,?_⟩
  rw [insert_append,PortSplice.insert,viaAt]
  rfl

variable {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (Width ws) m)

abbrev Tours := RootedTour (smallOrder live m) (numbered live t false)

theorem build_matches {bits : Fin ws.length → Bool} (p : Picks t bits) :
    Matches (asTour live t false (skeleton live (chosen p)).build) p := by
  intro c
  let e := labelsEquiv ws m live
  let a := fromPosition t ((chosen p).pick c)
  have mem : a ∈ baseWord bits := (base_contains _ _).mpr (by
    intro k h
    change PortGraph.Vertex.row ((chosen p).pick c).1 _ = PortGraph.Vertex.clause k at h
    cases h)
  let s := skeleton live (chosen p)
  have step : s.consecutive (e.encode a) (e.encode (.clause c)) := by
    apply joined_consecutive
    apply inserted (labeledVia live (chosen p))
      (show e.encode a ∈ (baseWord bits).map e.encode from List.mem_map.mpr ⟨a,mem,rfl⟩)
    simp only [a,e,labeledVia_at,Choice.via_selected,Option.map_some]
  rw [Tour.prev_iff_next,asTour_next,s.successor (order_large ws m live) step,e.decode_encode]

theorem same_tour (u v : Tours live t)
    (same : (asTour live t false u).nextOf=(asTour live t false v).nextOf) : u=v := by
  let e := labelsEquiv ws m live
  apply Subtype.ext
  apply rooted_permutation_unique (order_large ws m live) (numbered live t false)
      u.val v.val u.property.2 v.property.2 (u.property.1.trans v.property.1.symm)
  funext a
  have step := congrArg e.encode (congrFun same (e.decode a))
  simpa only [e,asTour_next,WitnessEquiv.encode_decode] using step

/-- Both maps are executable and the decoder reads the clause predecessors. -/
def fiber (bits : Fin ws.length → Bool) :
    WitnessEquiv (Picks t bits) {u : Tours live t // decodeBits live t false u=bits} where
  encode p := ⟨(skeleton live (chosen p)).build,
    (decodeBits_eq live t false _).trans (skeleton_reads live t (chosen p))⟩
  decode u := read (asTour live t false u.val) ((decodeBits_eq live t false u.val).symm.trans u.property)
  decode_encode p := picks_unique _ _ _ (read_matches _ _) (build_matches live t p)
  encode_decode u := by
    have a := (decodeBits_eq live t false u.val).symm.trans u.property
    let p := read (asTour live t false u.val) a
    exact Subtype.ext (same_tour live t _ _ (determined _ _ p (skeleton_reads live t (chosen p)) a
      (build_matches live t p) (read_matches _ a)))

end NPFormal.OptionalTour
