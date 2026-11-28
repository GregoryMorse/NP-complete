import DeletionPortSwitches
import DeletionArcTag
import DeletionCliqueAdapters
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortProduct
open TightCoverBudget DeletionCliqueBudget DeletionPorts DeletionPortInventory DeletionPortSwitches
open DeletionFan (Fan edge edge_member missedEdges)

structure Certificate {n : Nat} (p : Fan n) (b : Islands p) (q : Nat) where
  owner : Fin n → Fin q
  fits : q≤n
  blocks : cliques p.edges owner
  positive : ∀ i,1≤p.width i
  oneBlock : ∀ i,b.marked i=true → owner (edge p i).1=owner (edge p i).2
  protects : ∀ i,b.marked i=false → p.width i=1 → owner (edge p i).1=owner (edge p i).2 →
    protectedEdge p.edges owner (edge p i)

abbrev Cover {n : Nat} (p : Fan n) (q : Nat) := {w // DeletionCliqueAdapters.Core (q:=q) p w}

theorem isolated_neighbor {n : Nat} {p : Fan n} (b : Islands p) (side : Direction p)
    (marked : b.marked side.1=true) (v : Fin n)
    (neighbor : adjacent p.edges (origin p side) v) : v=destination p side := by
  rcases neighbor with forward | backward
  · obtain ⟨i,member⟩ := List.mem_iff_get.mp forward
    have same : edge p i=(origin p side,v) := member
    have orig : origin p side=origin p (i,false) := (congrArg Prod.fst same).symm
    have dest : v=destination p (i,false) := (congrArg Prod.snd same).symm
    exact (b.separate side (i,false) marked orig).symm ▸ dest
  · obtain ⟨i,member⟩ := List.mem_iff_get.mp backward
    have same : edge p i=(v,origin p side) := member
    have orig : origin p side=origin p (i,true) := (congrArg Prod.snd same).symm
    have dest : v=destination p (i,true) := (congrArg Prod.fst same).symm
    exact (b.separate side (i,true) marked orig).symm ▸ dest

theorem one_selected {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q)
    (core : Cover p q) (d : Direction p) (marked : b.marked d.1=true) :
    core.val (origin p d)=(d.2 == core.val (edge p d.1).2) := by
  let i := d.1
  have touched := core.property.1 (edge p i) (edge_member p i)
  have bound := Nat.le_of_eq core.property.2
  obtain ⟨v,kept,inBlock⟩ := tight_cover_fills p.edges c.owner c.blocks core.val
    core.property.1 c.fits bound (c.owner (edge p i).1)
  have someRetained : core.val (edge p i).1=false ∨ core.val (edge p i).2=false := by
    by_cases atLeft : v=(edge p i).1
    · exact Or.inl (atLeft ▸ kept)
    · have joins := c.blocks (edge p i).1 v (Ne.symm atLeft) inBlock.symm
      have atRight : v=(edge p i).2 := isolated_neighbor b (i,false) marked v joins
      exact Or.inr (atRight ▸ kept)
  obtain ⟨index,side⟩ := d
  dsimp only [i] at touched someRetained
  cases left : core.val (edge p index).1 <;> cases right : core.val (edge p index).2 <;>
    cases side <;> simp [origin,left,right] at touched someRetained ⊢

def lift {n : Nat} {p : Fan n} (b : Islands p) (core : Fin n → Bool)
    (tags : Fin p.edges.length → Bool) : Arc p → Bool := extend core ∘ exchange b tags

def cellHeight (chosen tagged side exit : Bool) : Nat :=
  let slot := arcCut chosen tagged
  let vertex : Fin 2 := if side then 1 else 0
  DeletionArcTag.heightAfter slot (if exit then .exit vertex else .entry vertex)

theorem internal_rank : ∀ (chosen tag side : Bool),((side==chosen) && !tag)=false →
    cellHeight chosen tag side false<cellHeight chosen tag side true := by decide

theorem connector_rank : ∀ (chosen tag side : Bool),((side==chosen) && tag)=false →
    cellHeight chosen tag side true<cellHeight chosen tag (!side) false := by decide

def height {n : Nat} {p : Fan n} (b : Islands p) (core : Fin n → Bool) (tags : Fin p.edges.length → Bool)
    (v : Vertex p) : Nat :=
  let original := rank (extend core) v
  let atPort := fun (u : Fin n) (outward : Bool) =>
    match locate b u with
    | none => original
    | some d => cellHeight (core (edge p d.1).2) (tags d.1) d.2 outward
  match v with
  | .entry u => atPort u false
  | .exit u => atPort u true
  | .detour _ => original

theorem lift_acyclic {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q)
    (core : Cover p q) (tags : Fin p.edges.length → Bool) : DAG p (lift b core.val tags) := by
  apply ranked_DAG p _ (height b core.val tags)
  intro arc remains
  cases arc with
  | internal v =>
    cases loc : locate b v with
    | none =>
      have kept : extend core.val (.internal v : Arc p)=false := by simpa [lift,exchange,loc] using remains
      simpa [height,start,finish,loc] using rank_increases p (extend core.val) core.property.1 _ kept
    | some side =>
      have ⟨marked,atVertex⟩ := locate_facts b v side loc
      have selected : core.val v=(side.2 == core.val (edge p side.1).2) :=
        atVertex ▸ one_selected c core side marked
      have stays : ((side.2==core.val (edge p side.1).2) && !(tags side.1))=false := by
        cases flip : tags side.1 <;> simp [lift,exchange,loc,flip,extend,selected] at remains ⊢ <;> assumption
      simpa [height,start,finish,loc] using internal_rank _ _ _ stays
  | direct side =>
    cases marked : b.marked side.1
    · have locOrigin := unmarked_origin b side marked
      have locDest : locate b (destination p side)=none := by
        rw [← opposite_origin p side]
        exact unmarked_origin b (opposite side) marked
      have kept : extend core.val (.direct side : Arc p)=false := by rfl
      simpa [height,start,finish,locOrigin,locDest] using
        rank_increases p (extend core.val) core.property.1 _ kept
    · have locOrigin := locate_origin b side marked
      have locDest : locate b (destination p side)=some (opposite side) := by
        rw [← opposite_origin p side]
        exact locate_origin b (opposite side) marked
      have selected := one_selected c core side marked
      have stays : ((side.2==core.val (edge p side.1).2) && tags side.1)=false := by
        cases flip : tags side.1 <;> simp [lift,exchange,marked,flip,extend,selected] at remains ⊢ <;> assumption
      simpa [height,start,finish,locOrigin,locDest,opposite] using connector_rank _ _ _ stays
  | first path =>
    have loc := unmarked_origin b path.1 (detour_unmarked b path)
    simpa [height,start,finish,loc] using rank_increases p (extend core.val) core.property.1 (.first path) rfl
  | last path =>
    have loc : locate b (destination p path.1)=none := by
      rw [← opposite_origin p path.1]
      exact unmarked_origin b (opposite path.1) (detour_unmarked b path)
    simpa [height,start,finish,loc] using rank_increases p (extend core.val) core.property.1 (.last path) rfl

theorem lift_accepted {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q)
    (core : Cover p q) (tags : Fin p.edges.length → Bool) : accepts p (n-q) (lift b core.val tags) := by
  refine ⟨lift_acyclic c core tags,?_⟩
  rw [← cut_count]
  change cutCount p (extend core.val ∘ exchange b tags)≤n-q
  rw [exchange_count,cut_count,core_restrict,extension_aux_empty,List.length_nil,Nat.add_zero]
  exact Nat.le_of_eq core.property.2

abbrev Tags {n : Nat} {p : Fan n} (b : Islands p) :=
  {mask : Fin p.edges.length → Bool // ∀ i,b.marked i=false → mask i=false}

def tagsOf {n : Nat} {p : Fan n} (b : Islands p) (w : Arc p → Bool) : Tags b :=
  ⟨fun i => b.marked i && (w (.direct (i,false)) || w (.direct (i,true))),
    fun i absent => by simp [absent]⟩

def restore {n : Nat} {p : Fan n} (b : Islands p) (w : Arc p → Bool) : Arc p → Bool :=
  w ∘ exchange b (tagsOf b w).val

theorem flags_cut {n k : Nat} {p : Fan n} {b : Islands p} {w : Arc p → Bool}
    (proof : Inventory p w k b.marked) (side : Direction p) (cut : w (.direct side)=true) :
    (tagsOf b w).val side.1=true := by
  have marked := proof.marked_misses side.1 ((proof.connector side).mp cut).1
  obtain ⟨i,direction⟩ := side
  cases direction <;> simp [tagsOf,marked,cut]

theorem tagged_miss {n k : Nat} {p : Fan n} {b : Islands p} {w : Arc p → Bool}
    (proof : Inventory p w k b.marked) (i : Fin p.edges.length) (active : (tagsOf b w).val i=true) :
    b.marked i=true ∧ i∈missedEdges p (coreMask w) := by
  have both := (Bool.and_eq_true _ _).mp active
  refine ⟨both.1,?_⟩
  rcases (Bool.or_eq_true_iff.mp both.2) with first | last
  · exact ((proof.connector (i,false)).mp first).1
  · exact ((proof.connector (i,true)).mp last).1

theorem restored_direct_clear {n k : Nat} {p : Fan n} {b : Islands p} {w : Arc p → Bool}
    (proof : Inventory p w k b.marked) (side : Direction p) :
    restore b w (.direct side)=false := by
  cases flag : (tagsOf b w).val side.1
  · have kept : w (.direct side)=false := Bool.eq_false_iff.mpr (fun cut => by
      have tagged := flags_cut proof side cut
      rw [flag] at tagged
      contradiction)
    simp [restore,exchange,flag,kept]
  · obtain ⟨marked,missed⟩ := tagged_miss proof side.1 flag
    have ends := (missed_iff p (coreMask w) side.1).mp missed
    have kept : w (.internal (origin p side))=false := by
      obtain ⟨i,choice⟩ := side
      cases choice
      · exact ends.1
      · exact ends.2
    simp [restore,exchange,marked,flag,kept]

theorem restored_aux_clear {n k : Nat} {p : Fan n} {b : Islands p} {w : Arc p → Bool}
    (proof : Inventory p w k b.marked) : deletedAux p (restore b w)=[] := by
  unfold deletedAux
  apply List.filter_eq_nil_iff.mpr
  intro a member
  obtain ⟨side,_,bundle⟩ := List.mem_flatMap.mp member
  rcases List.mem_cons.mp bundle with rfl | paths
  · exact Bool.eq_false_iff.mp (restored_direct_clear proof side)
  · obtain ⟨j,_,slot⟩ := List.mem_flatMap.mp paths
    simp only [List.mem_cons,List.not_mem_nil,or_false] at slot
    rcases slot with rfl | rfl
    · exact Bool.eq_false_iff.mp (proof.detours_clear ⟨side,j⟩).1
    · exact Bool.eq_false_iff.mp (proof.detours_clear ⟨side,j⟩).2

theorem restored_keeps_core {n k : Nat} {p : Fan n} {b : Islands p} {w : Arc p → Bool}
    (proof : Inventory p w k b.marked) (v : Fin n) (cut : coreMask w v=true) :
    coreMask (restore b w) v=true := by
  cases loc : locate b v with
  | none => simpa [coreMask,restore,exchange,loc] using cut
  | some side =>
    cases flag : (tagsOf b w).val side.1
    · simpa [coreMask,restore,exchange,loc,flag] using cut
    · have ends := (missed_iff p (coreMask w) side.1).mp (tagged_miss proof side.1 flag).2
      have before : coreMask w (origin p side)=false := by
        obtain ⟨i,rev⟩ := side
        cases rev
        · exact ends.1
        · exact ends.2
      rw [(locate_facts b v side loc).2,cut] at before
      contradiction

theorem restored_covers {n k : Nat} {p : Fan n} {b : Islands p} {w : Arc p → Bool}
    (proof : Inventory p w k b.marked) : covers p.edges (coreMask (restore b w)) := by
  intro e member
  obtain ⟨i,equal⟩ := List.mem_iff_get.mp member
  have indexed : edge p i=e := equal
  subst e
  apply Bool.or_eq_true_iff.mpr
  by_cases missed : i∈missedEdges p (coreMask w)
  · let side := chargedSide p w i
    have cut : w (.direct side)=true := (proof.connector side).mpr ⟨missed,rfl⟩
    have mark := proof.marked_misses i missed
    have flag := flags_cut proof side cut
    have chosen : coreMask (restore b w) (origin p side)=true := by
      simpa [coreMask,restore,exchange,locate_origin b side mark,flag] using cut
    cases h : side.2
    · have first : origin p side=(edge p i).1 := by simp [origin,h,show side.1=i from rfl]
      exact Or.inl (first ▸ chosen)
    · have last : origin p side=(edge p i).2 := by simp [origin,h,show side.1=i from rfl]
      exact Or.inr (last ▸ chosen)
  · cases left : coreMask w (edge p i).1
    · cases right : coreMask w (edge p i).2
      · exact (missed ((missed_iff _ _ _).mpr ⟨left,right⟩)).elim
      · exact Or.inr (restored_keeps_core proof _ right)
    · exact Or.inl (restored_keeps_core proof _ left)

theorem restored_core {n q : Nat} {p : Fan n} {b : Islands p} {w : Arc p → Bool}
    (proof : Inventory p w (n-q) b.marked) : DeletionCliqueAdapters.Core (q:=q) p (coreMask (restore b w)) := by
  refine ⟨restored_covers proof,?_⟩
  have count : cutCount p (restore b w)=n-q := (exchange_count b (tagsOf b w).val w).trans
    ((cut_count p w).trans proof.spent)
  simpa only [cut_count,restored_aux_clear proof,List.length_nil,Nat.add_zero] using count

theorem flags_after_lift {n q : Nat} {p : Fan n} {b : Islands p} (core : Cover p q) (tags : Tags b) :
    (tagsOf b (lift b core.val tags.val)).val=tags.val := by
  funext i
  cases mark : b.marked i
  · simp [tagsOf,mark,tags.property i mark]
  · cases flip : tags.val i
    · simp [tagsOf,lift,exchange,extend,mark,flip]
    · have meets := core.property.1 (edge p i) (edge_member p i)
      simpa [tagsOf,lift,exchange,extend,origin,mark,flip] using meets

def witnesses {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q) :
    WitnessEquiv {w // accepts p (n-q) w} (Cover p q × Tags b) where
  encode w :=
    let proof := inventory p c.owner c.blocks c.fits c.positive b.marked c.protects w.val w.property
    (⟨coreMask (restore b w.val),restored_core proof⟩,tagsOf b w.val)
  decode x := ⟨lift b x.1.val x.2.val,lift_accepted c x.1 x.2.val⟩
  decode_encode w := by
    let proof := inventory p c.owner c.blocks c.fits c.positive b.marked c.protects w.val w.property
    have normalized := extend_restrict p (restore b w.val) (by rw [restored_aux_clear proof]; rfl)
    apply Subtype.ext
    change extend (coreMask (restore b w.val)) ∘ exchange b (tagsOf b w.val).val=w.val
    rw [normalized]
    funext a
    exact congrArg w.val (exchange_twice b _ a)
  encode_decode x := by
    have same := flags_after_lift x.1 x.2
    apply Prod.ext
    · apply Subtype.ext
      funext v
      change lift b x.1.val x.2.val
        (exchange b (tagsOf b (lift b x.1.val x.2.val)).val (.internal v))=x.1.val v
      rw [same]
      change extend x.1.val (exchange b x.2.val (exchange b x.2.val (.internal v)))=x.1.val v
      rw [exchange_twice]
      rfl
    · exact Subtype.ext same

/-- A single marked pair provides two distinct cuts for every core cover. -/
theorem marked_count_lower {n q : Nat} {p : Fan n} {b : Islands p} (c : Certificate p b q)
    (i : Fin p.edges.length) (marked : b.marked i=true)
    (source : Enumeration (Cover p q)) (target : Enumeration {w // accepts p (n-q) w}) :
    2*source.values.length≤target.values.length := by
  let tags (bit : Bool) : Tags b :=
    ⟨fun j => decide (j=i) && bit,fun j absent => by
      have different : j≠i := by
        intro eq
        subst j
        simp [marked] at absent
      simp [different]⟩
  let bits : Enumeration Bool := ⟨[false,true],by decide,fun b => by cases b <;> simp⟩
  let pairs := source.product bits
  let codec := witnesses c
  let liftPair : Cover p q × Bool → {w // accepts p (n-q) w} := fun (cover,bit) => codec.decode (cover,tags bit)
  have injective : Function.Injective liftPair := by
    intro x y same
    have equal : (x.1,tags x.2)=(y.1,tags y.2) := codec.symm.encode_injective same
    refine Prod.ext (congrArg (fun t : Cover p q × Tags b => t.1) equal) ?_
    simpa [tags] using congrArg (fun t : Cover p q × Tags b => t.2.val i) equal
  have unique : (pairs.values.map liftPair).Nodup :=
    pairs.nodup.map liftPair (fun _ _ distinct same => distinct (injective same))
  have bound := unique.length_le_of_subset (l₂:=target.values) (fun mask _ => target.complete mask)
  simpa [pairs,bits,Enumeration.product_length,Nat.mul_comm] using bound

end NPFormal.DeletionPortProduct
