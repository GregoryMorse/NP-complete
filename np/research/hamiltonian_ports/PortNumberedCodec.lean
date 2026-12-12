import PortNumbering
import PortEntrance
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PortNumbering
open PortGraph PortSplice PortTraversal PortCodec GuardedUniqueness HamiltonianMatrix PermutationMatrix

theorem order_large (ws : List Nat) (m : Nat) (live : ws≠[]) : 3≤Order ws m := by
  cases ws with
  | nil => exact (live rfl).elim
  | cons d rest =>
    unfold Order PortLabels.terminal PortLabels.connectorStart PortLabels.clauseStart
    rw [PortLabels.rowLengths_formula]
    simp only [List.length_cons]
    omega

abbrev smallOrder {ws : List Nat} (live : ws≠[]) (m : Nat) : 2≤Order ws m :=
  Nat.le_trans (by decide) (order_large ws m live)

section Build
variable {ws : List Nat} {m : Nat} {t : Tape (Width ws) m} {mandatory : Bool}
variable {bits : Fin ws.length → Bool} (live : ws≠[]) (choice : Choice t mandatory bits)

def labeledVia (u : Fin (Order ws m)) : Option (Fin (Order ws m)) :=
  let e := labelsEquiv ws m live
  (choice.via (e.decode u)).map e.encode

theorem labeledVia_at (u : Vertex ws m) :
    labeledVia live choice ((labelsEquiv ws m live).encode u) =
      (choice.via u).map (labelsEquiv ws m live).encode := by
  simp only [labeledVia,(labelsEquiv ws m live).decode_encode]

theorem labeledVia_shape {u v : Fin (Order ws m)} (h : labeledVia live choice u=some v) :
    ∃ c, u=(labelsEquiv ws m live).encode (fromPosition t (choice.pick c)) ∧
      v=(labelsEquiv ws m live).encode (.clause c) := by
  obtain ⟨x,seen,returned⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨c,arrived,rfl⟩ := choice.via_shape seen
  exact ⟨c,((labelsEquiv ws m live).encode_decode u).symm.trans (congrArg _ arrived.symm),returned.symm⟩

theorem labeled_link {u v : Vertex ws m} (h : link (Arc t mandatory) choice.via u v) :
    link (PortCodec.Arc (numbered live t mandatory)) (labeledVia live choice)
      ((labelsEquiv ws m live).encode u) ((labelsEquiv ws m live).encode v) := by
  unfold link at h ⊢
  rw [labeledVia_at]
  cases detour : choice.via u with
  | none => exact (numbered_iff live t mandatory _ _).mpr (by rwa [detour] at h)
  | some d =>
    rw [detour] at h
    exact ⟨(numbered_iff live t mandatory _ _).mpr h.1,(numbered_iff live t mandatory _ _).mpr h.2⟩

private theorem walk_transport {V : Type} {a b : V} {xs : List V} {f g : V → V → Prop}
    (h : SelectorWalk.WalkBetween f a xs b) (includeEdge : ∀ u v, f u v → g u v) :
    SelectorWalk.WalkBetween g a xs b := by
  induction xs generalizing a with
  | nil => exact includeEdge _ _ h
  | cons x rest ih => exact ⟨includeEdge _ _ h.1,ih h.2⟩

def skeleton : Skeleton (smallOrder live m) (numbered live t mandatory) where
  inside := (suffix bits ws.length (Nat.le_refl _)).map (labelsEquiv ws m live).encode
  via := labeledVia live choice
  uniqueBase := by
    change ((baseWord (m:=m) (width:=Width ws) bits).map (labelsEquiv ws m live).encode).Nodup
    exact (base_nodup _).map _ (fun _ _ absent same => absent (number_injective (congrArg Fin.val same)))
  edges := by
    let e := labelsEquiv ws m live
    have walk := walk_transport choice.base_walk (fun _ _ h => labeled_link live choice h)
    exact SelectorWalk.map_walk e.encode walk
  separate a _ b seen member := by
    let e := labelsEquiv ws m live
    obtain ⟨c,_,hb⟩ := labeledVia_shape live choice seen
    rw [hb] at member
    change e.encode (.clause c) ∈ (baseWord (m:=m) (width:=Width ws) bits).map e.encode at member
    obtain ⟨v,inBase,same⟩ := List.mem_map.mp member
    exact (base_contains _ _).mp inBase _ (number_injective (congrArg Fin.val same))
  uniqueDetours a _ b _ c x y := by
    obtain ⟨i,atA,atC⟩ := labeledVia_shape live choice x
    obtain ⟨j,atB,atC'⟩ := labeledVia_shape live choice y
    have same : (PortGraph.Vertex.clause i : Vertex ws m)=.clause j :=
      number_injective (congrArg Fin.val (atC.symm.trans atC'))
    have q := PortGraph.Vertex.clause.inj same
    subst j
    exact atA.trans atB.symm
  complete u := by
    let e := labelsEquiv ws m live
    have mapBack := e.encode_decode u
    rw [← mapBack]
    have base := base_contains (m:=m) (width:=Width ws) bits
    cases here : e.decode u with
    | spine j =>
      exact Or.inl (List.mem_map.mpr ⟨.spine j,(base _).mpr (fun c h => by cases h),rfl⟩)
    | row j a =>
      exact Or.inl (List.mem_map.mpr ⟨.row j a,(base _).mpr (fun c h => by cases h),rfl⟩)
    | clause c =>
      let a := fromPosition t (choice.pick c)
      have atRow : a ∈ baseWord bits := (base _).mpr (by
        intro k h
        change PortGraph.Vertex.row (choice.pick c).1 _ = PortGraph.Vertex.clause k at h
        cases h)
      refine Or.inr ⟨e.encode a,List.mem_map.mpr ⟨a,atRow,rfl⟩,?_⟩
      rw [labeledVia_at,choice.via_selected]
      rfl

theorem skeleton_entrance (j : Fin ws.length) :
    (skeleton live choice).consecutive ((labelsEquiv ws m live).encode (.spine j.castSucc))
      ((labelsEquiv ws m live).encode (.row j (enterAt _ (bits j)))) := by
  let e := labelsEquiv ws m live
  apply joined_consecutive
  have seen := (entrance_base (width:=Width ws) bits j).map e.encode
  exact seen.insert (labeledVia live choice) (by rw [labeledVia_at,choice.via_spine]; rfl)

end Build

section Semantics
variable {ws : List Nat} {m : Nat} (live : ws≠[]) (t : Tape (Width ws) m)

abbrev RawExact :=
  {bits : Fin ws.length → Bool // ∀ c,ExactlyOne ((clauseLayout t true).lit bits c)}
abbrev RawDecision :=
  {bits : Fin ws.length → Bool // ∀ c,∃ i,(clauseLayout t false).lit bits c i=true}

def asTour (mandatory : Bool) (p : RootedTour (smallOrder live m) (numbered live t mandatory)) :
    Tour (Arc t mandatory) :=
  ofOrder (order_large ws m live) ((permutationOrder p.val).trans (labelsEquiv ws m live).symm)
    (fun i => of_decide_eq_true (p.property.2 i))

theorem asTour_next (mandatory : Bool) (p : RootedTour (smallOrder live m) (numbered live t mandatory)) (v : Vertex ws m) :
    (asTour live t mandatory p).nextOf v=(labelsEquiv ws m live).decode
      ((fromTraversal (order_large ws m live) (numbered live t mandatory) p.val p.property.2).nextOf
        ((labelsEquiv ws m live).encode v)) := rfl

theorem skeleton_reads {mandatory : Bool} {bits : Fin ws.length → Bool}
    (choice : Choice t mandatory bits) :
    (clauseLayout t mandatory).assignment (asTour live t mandatory (skeleton live choice).build)=bits := by
  classical
  funext j
  let e := labelsEquiv ws m live
  let tour := asTour live t mandatory (skeleton live choice).build
  have next := (skeleton live choice).successor (order_large ws m live) (skeleton_entrance live choice j)
  have step : tour.nextOf (.spine j.castSucc)=.row j (enterAt _ (bits j)) := by
    change (asTour live t mandatory (skeleton live choice).build).nextOf (.spine j.castSucc)=_
    rw [asTour_next,next,e.decode_encode]
  change @ite Bool (tour.nextOf (.spine j.castSucc)=.row j (left _))
    (Classical.propDecidable _) true false=bits j
  cases h : bits j
  · have other : tour.nextOf (.spine j.castSucc)≠.row j (left _) := by
      rw [step]
      simpa only [enterAt,h,Bool.false_eq_true,ite_false] using (ends t mandatory j).apart.symm
    exact ite_eq_right other
  · have enter : tour.nextOf (.spine j.castSucc)=.row j (left _) := by
      simpa only [enterAt,h,ite_true] using step
    exact ite_eq_left enter

def decodeBits (mandatory : Bool) (p : RootedTour (smallOrder live m) (numbered live t mandatory)) :
    Fin ws.length → Bool := fun j =>
  decide ((asTour live t mandatory p).nextOf (.spine j.castSucc)=.row j (left _))

theorem decodeBits_eq (mandatory : Bool) (p : RootedTour (smallOrder live m) (numbered live t mandatory)) :
    decodeBits live t mandatory p=(clauseLayout t mandatory).assignment (asTour live t mandatory p) := by
  funext j
  let tour := asTour live t mandatory p
  change decide (tour.nextOf (.spine j.castSucc)=.row j (left _)) =
    @ite Bool (tour.nextOf (.spine j.castSucc)=.row j (left _)) (Classical.propDecidable _) true false
  by_cases h : tour.nextOf (.spine j.castSucc)=.row j (left _)
  · rw [decide_eq_true h,ite_eq_left h]
  · rw [decide_eq_false h,ite_eq_right h]

def exactDecode (p : RootedTour (smallOrder live m) (numbered live t true)) : RawExact t :=
  ⟨decodeBits live t true p,by
    rw [decodeBits_eq]
    exact (clauseLayout t true).exact_clauses (asTour live t true p) (mandatory_slot_missing t)⟩

def exactEncode (bits : RawExact t) : RootedTour (smallOrder live m) (numbered live t true) :=
  (skeleton live (exactChoice t bits.val bits.property)).build

def exact : WitnessEquiv (RawExact t) (RootedTour (smallOrder live m) (numbered live t true)) where
  encode := exactEncode live t
  decode := exactDecode live t
  decode_encode bits := by
    apply Subtype.ext
    change decodeBits live t true (exactEncode live t bits)=bits.val
    rw [decodeBits_eq]
    exact skeleton_reads live t (exactChoice t bits.val bits.property)
  encode_decode p := by
    let q := exactEncode live t (exactDecode live t p)
    let e := labelsEquiv ws m live
    have sameBits := skeleton_reads live t (exactChoice t (exactDecode live t p).val (exactDecode live t p).property)
    have same := exact_successor_unique (clauseLayout t true) (coverage t true)
      (asTour live t true q) (asTour live t true p) (mandatory_slot_missing t)
      (sameBits.trans (decodeBits_eq live t true p))
    have arcAgreement :
        (fromTraversal (order_large ws m live) (numbered live t true) q.val q.property.2).nextOf=
        (fromTraversal (order_large ws m live) (numbered live t true) p.val p.property.2).nextOf := by
      funext a
      have step := congrArg e.encode (congrFun same (e.decode a))
      simpa only [e,asTour_next,WitnessEquiv.encode_decode] using step
    exact Subtype.ext (rooted_permutation_unique (order_large ws m live) (numbered live t true)
      q.val p.val q.property.2 p.property.2 (q.property.1.trans p.property.1.symm) arcAgreement)

theorem decision : Nonempty (RawDecision t) ↔ Nonempty (RootedTour (smallOrder live m) (numbered live t false)) := by
  constructor
  · rintro ⟨bits⟩
    exact ⟨(skeleton live (optionalChoice t bits.val bits.property)).build⟩
  · rintro ⟨p⟩
    let tour := asTour live t false p
    exact ⟨⟨(clauseLayout t false).assignment tour,(clauseLayout t false).optional_clauses tour⟩⟩

end Semantics

end NPFormal.PortNumbering
