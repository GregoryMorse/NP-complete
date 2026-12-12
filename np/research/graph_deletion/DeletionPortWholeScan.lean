import DeletionPortScanConditions
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortWholeScan
open TightCoverBudget (Edges)
open DeletionPortParser (pairs layout vertexName used incoming outgoing proposedFan)
open DeletionPortScanConditions (entry exit PortShape unused_path unique_ports used_iff)
open DeletionAsymmetricPorts (Path Vertex Arc start finish)
open DeletionPorts (origin destination)
open DeletionPortShapeInventory (ends inventoryMatch link_iff)

def coreLabels {m : Nat} (raw : Edges m) : List (Fin m) :=
  (pairs raw).flatMap fun (a,b) => [a,b]

def scanVertices {m : Nat} (raw : Edges m) : List (Fin m) :=
  coreLabels raw ++ (List.finRange m).filter (fun v => !(used (pairs raw) v))

def detourBlock {m : Nat} (raw : Edges m) (v : Fin m) : Edges m :=
  if used (pairs raw) v then [] else
    match incoming raw v,outgoing raw v with
    | [a],[b] => [(a,v),(v,b)]
    | _,_ => []

def detourArcs {m : Nat} (raw : Edges m) : Edges m :=
  (List.finRange m).flatMap (detourBlock raw)

def directBlock {m : Nat} (raw : Edges m) (i : Fin (pairs raw).length) : Edges m :=
  ((outgoing raw (exit raw i)).filter (used (pairs raw))).map (fun v => (exit raw i,v))

def directArcs {m : Nat} (raw : Edges m) : Edges m :=
  (List.finRange (pairs raw).length).flatMap (directBlock raw)

def scanArcs {m : Nat} (raw : Edges m) : Edges m := (pairs raw ++ detourArcs raw) ++ directArcs raw

theorem core_mem {m : Nat} (raw : Edges m) (v : Fin m) : v ∈ coreLabels raw ↔ used (pairs raw) v = true := by
  rw [coreLabels,used,List.mem_flatMap,List.any_eq_true]
  simp

private theorem all_slots {A : Type} (xs : List A) : (List.finRange xs.length).map xs.get = xs := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp

theorem core_order {m : Nat} (raw : Edges m) : coreLabels raw =
    ((List.finRange (pairs raw).length).flatMap (fun i => [Vertex.entry i,Vertex.exit i])).map (vertexName raw) := by
  simp only [List.map_flatMap, List.map_cons, List.map_nil, vertexName]
  change ((pairs raw).flatMap fun p => [p.1,p.2]) =
    ((List.finRange (pairs raw).length).flatMap fun i => [((pairs raw).get i).1,((pairs raw).get i).2])
  have same := congrArg (fun (tape : Edges m) => tape.flatMap (fun p => [p.1,p.2])) (all_slots (pairs raw))
  simpa only [List.flatMap_map,Function.comp_def] using same.symm

theorem scan_vertices {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live) :
    (scanVertices raw).Perm (List.finRange m) := by
  have mapped := valid.vertexLabels.distinct
  rw [DeletionPortRaw.vertices,List.map_append,← core_order raw] at mapped
  have clean := (List.nodup_append.mp mapped).1
  have fresh := (List.nodup_finRange m).filter (fun v => !(used (pairs raw) v))
  have disjoint : ∀ a ∈ coreLabels raw, ∀ b ∈ (List.finRange m).filter (fun v => !(used (pairs raw) v)), a ≠ b := by
    intro a here b there eq
    subst b
    have occupied := (core_mem raw a).mp here
    have rest := (List.mem_filter.mp there).2
    simp [occupied] at rest
  apply (List.perm_ext_iff_of_nodup (List.nodup_append.mpr ⟨clean,fresh,disjoint⟩) (List.nodup_finRange m)).mpr
  intro v
  constructor
  · intro _
    exact List.mem_finRange v
  · intro member
    cases check : used (pairs raw) v
    · exact List.mem_append.mpr (Or.inr (List.mem_filter.mpr ⟨member,by simp [check]⟩))
    · exact List.mem_append.mpr (Or.inl ((core_mem raw v).mpr check))

theorem blocks_nodup {A B : Type} {labels : List A} {emit : A → List B}
    (unique : labels.Nodup) (within : ∀ a ∈ labels, (emit a).Nodup)
    (across : ∀ a b, a ≠ b → ∀ e ∈ emit a, ∀ f ∈ emit b, e ≠ f) : (labels.flatMap emit).Nodup := by
  induction labels with
  | nil => simp
  | cons label tail ih =>
    obtain ⟨outside,rest⟩ := List.nodup_cons.mp unique
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨within _ List.mem_cons_self,ih rest (fun a h => within a (List.mem_cons_of_mem _ h)),?_⟩
    intro e left f right
    obtain ⟨b,inTail,there⟩ := List.mem_flatMap.mp right
    exact across label b (fun eq => outside (eq.symm ▸ inTail)) e left f there

theorem direct_member {m : Nat} (raw : Edges m) (a b : Fin m) : (a,b) ∈ directArcs raw ↔
    ∃ i, a = exit raw i ∧ b ∈ outgoing raw (exit raw i) ∧ used (pairs raw) b = true := by
  constructor
  · intro found
    obtain ⟨i,_,piece⟩ := List.mem_flatMap.mp found
    obtain ⟨v,selected,edge⟩ := List.mem_map.mp piece
    have target : v = b := congrArg Prod.snd edge
    exact ⟨i,(congrArg Prod.fst edge).symm,target ▸ (List.mem_filter.mp selected)⟩
  · rintro ⟨i,source,there,occupied⟩
    exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr
      ⟨b,List.mem_filter.mpr ⟨there,occupied⟩,Prod.ext source.symm rfl⟩⟩

private theorem direct_nodup {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live) :
    (directArcs raw).Nodup := by
  apply blocks_nodup (List.nodup_finRange _)
  · intro i _
    have unique : (outgoing raw (exit raw i)).Nodup := (List.nodup_finRange _).filter _
    apply List.pairwise_map.mpr
    exact (unique.filter _).imp (fun ne eq => ne (congrArg Prod.snd eq))
  · intro i j distinct e he f hf eq
    obtain ⟨v,_,firstImage⟩ := List.mem_map.mp he
    obtain ⟨w,_,secondImage⟩ := List.mem_map.mp hf
    have same := congrArg Prod.fst (firstImage.trans (eq.trans secondImage.symm))
    exact distinct ((unique_ports raw valid).2.1 same)

theorem detour_block {m : Nat} (raw : Edges m) (v : Fin m) {a b : Fin m}
    (unused : used (pairs raw) v = false) (ins : incoming raw v = [a]) (outs : outgoing raw v = [b]) :
    detourBlock raw v = [(a,v),(v,b)] := by
  simp [detourBlock,unused,ins,outs]

private theorem marked {m : Nat} (raw : Edges m) (i : Fin (pairs raw).length) :
    used (pairs raw) (entry raw i) = true ∧ used (pairs raw) (exit raw i) = true :=
  ⟨(used_iff raw _).mpr ⟨i,Or.inl rfl⟩,(used_iff raw _).mpr ⟨i,Or.inr rfl⟩⟩

theorem detour_member {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    {v : Fin m} {a : Fin m × Fin m} (member : a ∈ detourBlock raw v) :
    used (pairs raw) v = false ∧
      ((a.2 = v ∧ used (pairs raw) a.1 = true) ∨ (a.1 = v ∧ used (pairs raw) a.2 = true)) ∧ a ∈ raw := by
  have unused : used (pairs raw) v = false := by
    cases named : used (pairs raw) v
    · rfl
    · simp [detourBlock,named] at member
  obtain ⟨i,j,_,ins,outs⟩ := unused_path raw valid v unused
  rw [detour_block raw v unused ins outs] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  refine ⟨unused,?_⟩
  rcases member with h | h <;> subst a
  · exact ⟨Or.inl ⟨rfl,(marked raw i).2⟩,
      (DeletionPortSeeds.incoming_mem _ _ _).mp (by simp [ins])⟩
  · exact ⟨Or.inr ⟨rfl,(marked raw j).1⟩,
      (DeletionPortSeeds.outgoing_mem _ _ _).mp (by simp [outs])⟩

private theorem detours_nodup {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live) :
    (detourArcs raw).Nodup := by
  apply blocks_nodup (List.nodup_finRange _)
  · intro v _
    cases flag : used (pairs raw) v
    · obtain ⟨i,j,_,ins,outs⟩ := unused_path raw valid v flag
      rw [detour_block raw v flag ins outs]
      have separate : exit raw i ≠ v := by
        intro same
        have occupied := (marked raw i).2
        simp [same,flag] at occupied
      simp [separate]
    · simp [detourBlock,flag]
  · intro i j distinct e he f hf eq
    subst f
    obtain ⟨freeI,firstRole,_⟩ := detour_member raw valid he
    obtain ⟨freeJ,secondRole,_⟩ := detour_member raw valid hf
    rcases firstRole with ⟨tail,head⟩ | ⟨head,tail⟩ <;> rcases secondRole with ⟨tail',head'⟩ | ⟨head',tail'⟩
    · exact distinct (tail.symm.trans tail')
    · simp [head',freeJ] at head
    · simp [tail',freeJ] at tail
    · exact distinct (head.symm.trans head')

theorem pair_at {m : Nat} (raw : Edges m) (p : Fin m × Fin m) (member : p ∈ pairs raw) :
    ∃ i : Fin (pairs raw).length, entry raw i = p.1 ∧ exit raw i = p.2 := by
  obtain ⟨k,fit,found⟩ := List.mem_iff_getElem.mp member
  exact ⟨⟨k,fit⟩,congrArg Prod.fst found,congrArg Prod.snd found⟩

private theorem scan_nodup {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live) :
    (scanArcs raw).Nodup := by
  have core : (pairs raw).Nodup := by
    have all := (scan_vertices raw valid).nodup_iff.mpr (List.nodup_finRange m)
    have rawCore := (List.nodup_append.mp all).1
    have noPairs := List.pairwise_flatMap.mp rawCore
    exact noPairs.2.imp (by
      intro a b apart same
      subst b
      exact apart a.1 (by simp) a.1 (by simp) rfl)
  have roles : ∀ p ∈ pairs raw, used (pairs raw) p.1 = true ∧ used (pairs raw) p.2 = true := by
    intro p member
    obtain ⟨i,a,b⟩ := pair_at raw p member
    exact ⟨a ▸ (marked raw i).1,b ▸ (marked raw i).2⟩
  have disjoint : ∀ e ∈ pairs raw, ∀ f ∈ detourArcs raw,e ≠ f := by
    intro e coreHit f auxHit eq
    subst f
    obtain ⟨v,_,block⟩ := List.mem_flatMap.mp auxHit
    obtain ⟨free,assigned,_⟩ := detour_member raw valid block
    rcases assigned with ⟨b,_⟩ | ⟨a,_⟩
    · simpa [b,free] using (roles e coreHit).2
    · simpa [a,free] using (roles e coreHit).1
  unfold scanArcs
  apply List.nodup_append.mpr
  refine ⟨List.nodup_append.mpr ⟨core,detours_nodup raw valid,disjoint⟩,direct_nodup raw valid,?_⟩
  intro e prior f direct eq
  subst f
  obtain ⟨j,src,_,target⟩ := (direct_member raw e.1 e.2).mp direct
  rcases List.mem_append.mp prior with inCore | via
  · obtain ⟨i,ent,_⟩ := pair_at raw e inCore
    exact (unique_ports raw valid).2.2 i j (ent.trans src)
  · obtain ⟨v,_,block⟩ := List.mem_flatMap.mp via
    obtain ⟨free,ends,_⟩ := detour_member raw valid block
    rcases ends with ⟨b,_⟩ | ⟨a,_⟩
    · simp [b,free] at target
    · have busy := (marked raw j).2
      simp [←src,a,free] at busy

private theorem detour_rows {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (d : Path (layout raw)) :
    detourBlock raw (vertexName raw (.detour d)) =
      [(exit raw (origin (proposedFan raw) d.1),vertexName raw (.detour d)),
       (vertexName raw (.detour d),entry raw (destination (proposedFan raw) d.1))] := by
  have grades := (DeletionPortScanConditions.detour_scan_iff raw valid
    (origin (proposedFan raw) d.1) (destination (proposedFan raw) d.1) _).mp
      (List.get_mem (DeletionPortParser.detourNames raw d.1) d.2)
  exact detour_block _ _ grades.1 grades.2.1 grades.2.2

theorem scan_arcs {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) : (scanArcs raw).Perm raw := by
  have internal : ∀ p ∈ pairs raw, p ∈ raw := by
    intro p member
    obtain ⟨i,a,b⟩ := pair_at raw p member
    exact (link_iff valid _ _).mpr ⟨.internal i,a,b⟩
  apply (List.perm_ext_iff_of_nodup (scan_nodup raw valid) simple).mpr
  intro edge
  constructor
  · intro member
    rcases List.mem_append.mp member with initial | direct
    · rcases List.mem_append.mp initial with pair | detour
      · exact internal edge pair
      · obtain ⟨v,_,found⟩ := List.mem_flatMap.mp detour
        exact (detour_member raw valid found).2.2
    · obtain ⟨i,src,out,_⟩ := (direct_member raw edge.1 edge.2).mp direct
      exact (DeletionPortSeeds.outgoing_mem _ _ _).mp (src.symm ▸ out)
  · intro member
    obtain ⟨a,src,dst⟩ := (link_iff valid edge.1 edge.2).mp member
    have present : edge = ends (vertexName raw) a := Prod.ext src.symm dst.symm
    subst edge
    cases a with
    | internal i => exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.get_mem _ i))))
    | direct d available =>
      have rawEdge := (link_iff valid _ _).mpr ⟨.direct d available,rfl,rfl⟩
      refine List.mem_append.mpr (Or.inr ((direct_member _ _ _).mpr ⟨origin (proposedFan raw) d,rfl,?_,?_⟩))
      · exact (DeletionPortSeeds.outgoing_mem _ _ _).mpr rawEdge
      · exact (marked raw (destination (proposedFan raw) d)).1
    | first d =>
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      exact ⟨vertexName raw (.detour d),List.mem_finRange _,by simp [detour_rows raw valid d,ends,start,finish,exit]⟩
    | last d =>
      apply List.mem_append.mpr
      left
      apply List.mem_append.mpr
      right
      apply List.mem_flatMap.mpr
      exact ⟨vertexName raw (.detour d),List.mem_finRange _,by simp [detour_rows raw valid d,ends,start,finish,entry]⟩

theorem scan_inventories {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) : inventoryMatch raw (scanVertices raw) (scanArcs raw) :=
  (DeletionPortShapeInventory.matches_iff simple).mpr ⟨scan_vertices raw valid,scan_arcs raw valid simple⟩

end NPFormal.DeletionPortWholeScan
