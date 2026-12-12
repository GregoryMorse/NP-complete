import DeletionPortWholeScan
import DeletionPortEmission
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortWholeScanConverse
open TightCoverBudget (Edges)
open DeletionPortParser (pairs layout vertexName used incoming outgoing proposedFan base detourNames)
open DeletionPortScanConditions (entry exit PortShape used_iff detour_unused unique_ports direction_of_connector)
open DeletionPortWholeScan (scanVertices scanArcs coreLabels detourBlock direct_member detour_block pair_at)
open DeletionAsymmetricPorts (Path Vertex Arc Layout start finish)
open DeletionPorts (Direction origin destination)
open DeletionPortShapeInventory (ends inventoryMatch)

structure Roles {m : Nat} (raw : Edges m) : Prop where
  detour : ∀ v, used (pairs raw) v = false →
    ∃ i j, i ≠ j ∧ incoming raw v = [exit raw i] ∧ outgoing raw v = [entry raw j]
  direct : ∀ i v, used (pairs raw) v = true → v ∈ outgoing raw (exit raw i) →
    ∃ j, i ≠ j ∧ v = entry raw j

private theorem nodup_map {A B : Type} {xs : List A} {f : A → B} (unique : xs.Nodup)
    (injective : Function.Injective f) : (xs.map f).Nodup :=
  List.pairwise_map.mpr (unique.imp (fun ne eq => ne (injective eq)))

private theorem named_inj {A B : Type} {xs : List A} {f : A → B} (unique : (xs.map f).Nodup)
    {a b : A} (first : a ∈ xs) (second : b ∈ xs) (same : f a = f b) : a = b := by
  obtain ⟨i,hi,left⟩ := List.mem_iff_getElem.mp first
  obtain ⟨j,hj,right⟩ := List.mem_iff_getElem.mp second
  have fitsI : i < (xs.map f).length := by simpa using hi
  have fitsJ : j < (xs.map f).length := by simpa using hj
  have named : (xs.map f)[i]'fitsI = (xs.map f)[j]'fitsJ := by simp [left,right,same]
  have index := unique.eq_of_getElem_eq fitsI fitsJ named
  subst j
  exact left.symm.trans right

def distinctPorts {m : Nat} (raw : Edges m) : Prop :=
  Function.Injective (entry raw) ∧ Function.Injective (exit raw) ∧ ∀ i j, entry raw i ≠ exit raw j

theorem distinct_of_scan {m : Nat} (raw : Edges m) (unique : (scanVertices raw).Nodup) : distinctPorts raw := by
  have core : (coreLabels raw).Nodup := (List.nodup_append.mp unique).1
  rw [DeletionPortWholeScan.core_order] at core
  have enter (i : Fin (pairs raw).length) : (Vertex.entry i : Vertex (layout raw)) ∈
      (List.finRange (pairs raw).length).flatMap (fun j => [Vertex.entry j,Vertex.exit j]) :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp⟩
  have leave (i : Fin (pairs raw).length) : (Vertex.exit i : Vertex (layout raw)) ∈
      (List.finRange (pairs raw).length).flatMap (fun j => [Vertex.entry j,Vertex.exit j]) :=
    List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp⟩
  refine ⟨?_,?_,?_⟩
  · intro a b same
    exact Vertex.entry.inj (named_inj core (enter a) (enter b) same)
  · intro a b same
    exact Vertex.exit.inj (named_inj core (leave a) (leave b) same)
  · intro a b same
    cases named_inj core (enter a) (leave b) same

theorem base_nodup {m : Nat} (raw : Edges m) : (base raw).Nodup := by
  let ids := List.finRange (pairs raw).length
  have cartesian : (ids.flatMap (fun i => ids.map (fun j => (i,j)))).Nodup := by
    apply DeletionPortWholeScan.blocks_nodup (List.nodup_finRange _)
    · intro i _
      apply nodup_map (List.nodup_finRange _)
      intro a b same
      exact congrArg Prod.snd same
    · intro i j distinct a here b there eq
      obtain ⟨x,_,atA⟩ := List.mem_map.mp here
      obtain ⟨y,_,atB⟩ := List.mem_map.mp there
      exact distinct (congrArg Prod.fst (atA.trans (eq.trans atB.symm)))
  exact cartesian.filter _

theorem base_order {m : Nat} (raw : Edges m) : ∀ e ∈ base raw,e.1 < e.2 := by
  rintro ⟨i,j⟩ member
  exact ((DeletionPortRecognition.base_iff raw i j).mp member).1

private theorem typed_arc_inj {n : Nat} {p : DeletionFan.Fan n} (l : Layout p)
    (simple : p.edges.Nodup) (ordered : ∀ e ∈ p.edges, e.1 < e.2) :
    Function.Injective (fun a : Arc l => (start a,finish a)) := by
  intro a b same
  let shape := DeletionPortEmission.shape l
  have one : start a = start b := congrArg Prod.fst same
  have two : finish a = finish b := congrArg Prod.snd same
  have found : (DeletionPortEmission.raw l).get (DeletionPortEmission.arcID l a) =
      (DeletionPortEmission.raw l).get (DeletionPortEmission.arcID l b) := by
    rw [shape.endpoint a,shape.endpoint b,one,two]
  have pos := (DeletionPortEmission.raw_simple l simple ordered).eq_of_getElem_eq _ _ found
  exact (DeletionPortRaw.arcEquiv shape).encode_injective (Fin.ext pos)

private theorem direction_inj {m : Nat} (raw : Edges m) :
    Function.Injective (fun d : Direction (proposedFan raw) => (origin (proposedFan raw) d,destination (proposedFan raw) d)) := by
  intro a b same
  let probe : Layout (proposedFan raw) := ⟨fun _ => true,fun _ => 0⟩
  have endsSame : (start (.direct a rfl : Arc probe),finish (.direct a rfl : Arc probe)) =
      (start (.direct b rfl : Arc probe),finish (.direct b rfl : Arc probe)) :=
    Prod.ext (congrArg Vertex.exit (congrArg Prod.fst same)) (congrArg Vertex.entry (congrArg Prod.snd same))
  have sameArc := typed_arc_inj probe (base_nodup raw) (base_order raw) endsSame
  exact Arc.direct.inj sameArc

private theorem detour_neighbors {m : Nat} (raw : Edges m) (roles : Roles raw) (d : Path (layout raw)) :
    let v := vertexName raw (.detour d)
    incoming raw v = [exit raw (origin (proposedFan raw) d.1)] ∧
      outgoing raw v = [entry raw (destination (proposedFan raw) d.1)] := by
  let v := vertexName raw (.detour d)
  let i := origin (proposedFan raw) d.1
  let j := destination (proposedFan raw) d.1
  have links := (DeletionPortRecognition.detour_iff raw i j v).mp (List.get_mem (detourNames raw d.1) d.2)
  obtain ⟨_,_,_,ins,outs⟩ := roles.detour v links.1
  have predecessor := (DeletionPortSeeds.incoming_mem _ _ _).mpr links.2.1
  have successor := (DeletionPortSeeds.outgoing_mem _ _ _).mpr links.2.2
  rw [ins] at predecessor
  rw [outs] at successor
  rw [← List.mem_singleton.mp predecessor] at ins
  rw [← List.mem_singleton.mp successor] at outs
  exact ⟨ins,outs⟩

private theorem find_detour {m : Nat} (raw : Edges m) (v : Fin m) (unused : used (pairs raw) v = false)
    {i j : Fin (pairs raw).length} (different : i ≠ j) (ins : incoming raw v = [exit raw i])
    (outs : outgoing raw v = [entry raw j]) : ∃ d : Path (layout raw),
      origin (proposedFan raw) d.1 = i ∧ destination (proposedFan raw) d.1 = j ∧ vertexName raw (.detour d) = v := by
  have left : (exit raw i,v) ∈ raw := (DeletionPortSeeds.incoming_mem _ _ _).mp (by simp [ins])
  have right : (v,entry raw j) ∈ raw := (DeletionPortSeeds.outgoing_mem _ _ _).mp (by simp [outs])
  have member := (DeletionPortRecognition.detour_iff raw i j v).mpr ⟨unused,left,right⟩
  have alive := (DeletionPortRecognition.connector_iff raw i j).mpr (Or.inr ⟨v,unused,left,right⟩)
  obtain ⟨dir,source,finish⟩ := direction_of_connector raw different alive
  have located : v ∈ detourNames raw dir := by simp only [detourNames,source,finish]; exact member
  obtain ⟨index,bound,found⟩ := List.mem_iff_getElem.mp located
  exact ⟨⟨dir,⟨index,bound⟩⟩,source,finish,found⟩

private theorem private_labels {m : Nat} (raw : Edges m) (roles : Roles raw) (ports : distinctPorts raw) :
    Function.Injective (fun d : Path (layout raw) => vertexName raw (.detour d)) := by
  intro ⟨d,a⟩ ⟨e,b⟩ same
  have dRows := detour_neighbors raw roles ⟨d,a⟩
  have eRows := detour_neighbors raw roles ⟨e,b⟩
  change vertexName raw (.detour ⟨d,a⟩) = vertexName raw (.detour ⟨e,b⟩) at same
  rw [same] at dRows
  have ins := ports.2.1 (List.cons.inj (dRows.1.symm.trans eRows.1)).1
  have outs := ports.1 (List.cons.inj (dRows.2.symm.trans eRows.2)).1
  have sameSide : d = e := direction_inj raw (Prod.ext ins outs)
  subst e
  have clean : (detourNames raw d).Nodup := (List.nodup_finRange _).filter _
  have slot : a = b := Fin.ext (clean.eq_of_getElem_eq a.isLt b.isLt same)
  subst b
  rfl

theorem vertex_names {m : Nat} (raw : Edges m) (roles : Roles raw) (ports : distinctPorts raw) :
    Function.Injective (vertexName raw) := by
  have paired : ∀ i, used (pairs raw) (entry raw i) = true ∧ used (pairs raw) (exit raw i) = true :=
    fun i => ⟨(used_iff raw _).mpr ⟨i,Or.inl rfl⟩,(used_iff raw _).mpr ⟨i,Or.inr rfl⟩⟩
  have apartEntry (i : Fin (pairs raw).length) (d : Path (layout raw)) :
      entry raw i ≠ vertexName raw (.detour d) := by
    intro same
    have marked := (paired i).1
    simp [same,detour_unused] at marked
  have apartExit (i : Fin (pairs raw).length) (d : Path (layout raw)) :
      exit raw i ≠ vertexName raw (.detour d) := by
    intro same
    have marked := (paired i).2
    simp [same,detour_unused] at marked
  intro a b hit
  cases a <;> cases b
  · exact congrArg Vertex.entry (ports.1 hit)
  · exact False.elim (ports.2.2 _ _ hit)
  · exact False.elim (apartEntry _ _ hit)
  · exact False.elim (ports.2.2 _ _ hit.symm)
  · exact congrArg Vertex.exit (ports.2.1 hit)
  · exact False.elim (apartExit _ _ hit)
  · exact False.elim (apartEntry _ _ hit.symm)
  · exact False.elim (apartExit _ _ hit.symm)
  · exact congrArg Vertex.detour (private_labels raw roles ports hit)

private theorem arc_present {m : Nat} (raw : Edges m) (checked : inventoryMatch raw (scanVertices raw) (scanArcs raw))
    (a : Arc (layout raw)) : ends (vertexName raw) a ∈ raw := by
  cases a with
  | internal i =>
    exact (checked.2.2.2 _).mp (List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl (List.get_mem _ i)))))
  | direct d available => exact of_decide_eq_true available
  | first d =>
    exact ((DeletionPortRecognition.detour_iff raw _ _ _).mp (List.get_mem (detourNames raw d.1) d.2)).2.1
  | last d =>
    exact ((DeletionPortRecognition.detour_iff raw _ _ _).mp (List.get_mem (detourNames raw d.1) d.2)).2.2

private theorem recover_arc {m : Nat} (raw : Edges m) (roles : Roles raw) {edge : Fin m × Fin m}
    (member : edge ∈ scanArcs raw) : ∃ a : Arc (layout raw), ends (vertexName raw) a = edge := by
  rcases List.mem_append.mp member with initial | direct
  · rcases List.mem_append.mp initial with core | detour
    · obtain ⟨i,a,b⟩ := pair_at raw edge core
      exact ⟨.internal i,Prod.ext a b⟩
    · obtain ⟨v,_,hit⟩ := List.mem_flatMap.mp detour
      have unused : used (pairs raw) v = false := by
        cases flag : used (pairs raw) v
        · rfl
        · simp [detourBlock,flag] at hit
      obtain ⟨i,j,different,ins,outs⟩ := roles.detour v unused
      rw [detour_block raw v unused ins outs] at hit
      obtain ⟨d,source,target,located⟩ := find_detour raw v unused different ins outs
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
      rcases hit with h | h <;> subst edge
      · exact ⟨.first d,Prod.ext (congrArg (exit raw) source) located⟩
      · exact ⟨.last d,Prod.ext located (congrArg (entry raw) target)⟩
  · obtain ⟨i,source,out,occupied⟩ := (direct_member raw edge.1 edge.2).mp direct
    obtain ⟨j,different,target⟩ := roles.direct i edge.2 occupied out
    have arc : (exit raw i,entry raw j) ∈ raw :=
      (DeletionPortSeeds.outgoing_mem _ _ _).mp (target ▸ out)
    obtain ⟨d,left,right⟩ := direction_of_connector raw different
      ((DeletionPortRecognition.connector_iff raw i j).mpr (Or.inl arc))
    have available : (layout raw).direct d = true := by
      change decide ((exit raw (origin (proposedFan raw) d),entry raw (destination (proposedFan raw) d)) ∈ raw) = true
      rw [left,right]
      exact decide_eq_true arc
    exact ⟨.direct d available,Prod.ext ((congrArg (exit raw) left).trans source.symm)
      ((congrArg (entry raw) right).trans target.symm)⟩

theorem shape_from_scan {m : Nat} (raw : Edges m) (live : 0 < raw.length) (simple : raw.Nodup)
    (roles : Roles raw) (checked : inventoryMatch raw (scanVertices raw) (scanArcs raw)) : PortShape raw live := by
  have ports := distinct_of_scan raw (((DeletionPortShapeInventory.matches_iff simple).mp checked).1.nodup_iff.mpr
    (List.nodup_finRange m))
  have names := vertex_names raw roles ports
  have vertexTape : ((DeletionPortRaw.vertices (layout raw)).map (vertexName raw)).Perm (List.finRange m) := by
    apply (List.perm_ext_iff_of_nodup (nodup_map (DeletionPortEmission.vertices_nodup _) names)
      (List.nodup_finRange m)).mpr
    intro v
    refine ⟨fun _ => List.mem_finRange v,fun _ => ?_⟩
    cases flag : used (pairs raw) v
    · obtain ⟨_,_,different,ins,outs⟩ := roles.detour v flag
      obtain ⟨d,_,_,found⟩ := find_detour raw v flag different ins outs
      exact List.mem_map.mpr ⟨.detour d,DeletionPortRaw.vertex_member _ _,found⟩
    · obtain ⟨i,which⟩ := (used_iff raw v).mp flag
      rcases which with h | h
      · exact List.mem_map.mpr ⟨.entry i,DeletionPortRaw.vertex_member _ _,h.symm⟩
      · exact List.mem_map.mpr ⟨.exit i,DeletionPortRaw.vertex_member _ _,h.symm⟩
  have distinctArcs : Function.Injective (ends (vertexName raw)) := by
    intro a b same
    exact typed_arc_inj (layout raw) (base_nodup raw) (base_order raw)
      (Prod.ext (names (congrArg Prod.fst same)) (names (congrArg Prod.snd same)))
  have arcTape : ((DeletionPortRaw.arcs (layout raw)).map (ends (vertexName raw))).Perm raw := by
    apply (List.perm_ext_iff_of_nodup (nodup_map (DeletionPortEmission.arcs_nodup _) distinctArcs) simple).mpr
    intro e
    constructor
    · intro member
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp member
      exact arc_present raw checked a
    · intro member
      obtain ⟨a,hit⟩ := recover_arc raw roles ((checked.2.2.2 e).mpr member)
      exact List.mem_map.mpr ⟨a,DeletionPortRaw.arc_member _ _,hit⟩
  exact (DeletionPortShapeInventory.parser_inventories_iff raw live simple).mpr ⟨vertexTape,arcTape⟩

theorem shape_iff_scan {m : Nat} (raw : Edges m) (live : 0 < raw.length) (simple : raw.Nodup) :
    PortShape raw live ↔ Roles raw ∧ inventoryMatch raw (scanVertices raw) (scanArcs raw) := by
  constructor
  · intro valid
    exact ⟨⟨DeletionPortScanConditions.unused_path raw valid,DeletionPortScanConditions.direct_to_entry raw valid⟩,
      DeletionPortWholeScan.scan_inventories raw valid simple⟩
  · rintro ⟨roles,inventory⟩
    exact shape_from_scan raw live simple roles inventory

theorem recognizes_iff_scan {m : Nat} (raw : Edges m) (clean : DeletionFallbackCNF.Clean .directedArc raw) (k : Nat) :
    (DeletionDiscoveredViews.ports raw clean k).isSome = true ↔
      0 < raw.length ∧ 1 ≤ k ∧ 0 < (pairs raw).length ∧ 0 < (base raw).length ∧
      Roles raw ∧ inventoryMatch raw (scanVertices raw) (scanArcs raw) ∧ DeletionPortRecognition.widths raw k := by
  rw [DeletionPortRecognition.recognizes_iff raw clean k]
  constructor
  · rintro ⟨live,positive,haveCore,haveBase,shape,width⟩
    obtain ⟨roles,inventory⟩ := (shape_iff_scan raw live clean.simple).mp shape
    exact ⟨live,positive,haveCore,haveBase,roles,inventory,width⟩
  · rintro ⟨live,positive,haveCore,haveBase,roles,inventory,width⟩
    exact ⟨live,positive,haveCore,haveBase,(shape_iff_scan raw live clean.simple).mpr ⟨roles,inventory⟩,width⟩

end NPFormal.DeletionPortWholeScanConverse
