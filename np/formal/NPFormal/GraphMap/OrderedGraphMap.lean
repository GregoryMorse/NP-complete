import NPFormal.GraphMap.OrderedAttachments
import NPFormal.GraphMap.GraphMapData
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.OrderedGraphMap
open FiniteDomainTables OrderedSpine

abbrev chosen (p : Instance) := OrderedAttachments.layout p.n p.tables.length
abbrev last (p : Instance) := OrderedAttachments.startCount p.n p.tables.length+2
abbrev order (p : Instance) := TableIncidence.order p
abbrev labels (p : Instance) := TableIncidence.labelType p

theorem needed_order (p : Instance) (i j : Fin (order p)) (h : TableIncidence.needed p i j) :
    ((chosen p).attachment i).1.val<((chosen p).attachment j).1.val := by
  obtain ⟨v,t,rfl,rfl,_⟩ := h
  exact OrderedAttachments.separated p.n p.tables.length v t

theorem agree_iff (p : Instance) (w : (i : Fin (order p)) → labels p i) :
    TypedIncidence.Agrees (TableIncidence.needed p) (TableIncidence.links p) w ↔
      Agrees (TableIncidence.needed p) (TableIncidence.links p) w := by
  constructor
  · intro old i j required
    obtain ⟨v,t,rfl,rfl,scope⟩ := required
    exact old _ _ (TableIncidence.left_before_right p v t) ⟨v,t,rfl,rfl,scope⟩
  · intro newer i j _ required
    exact newer i j required

def patternCandidates (p : Instance) : WitnessEquiv (Σ _ : Fin (order p), Unit) (Fin (order p)) :=
  ⟨Sigma.fst,fun i => ⟨i,()⟩,fun ⟨_,()⟩ => rfl,fun _ => rfl⟩

def patternIds (p : Instance) : WitnessEquiv (Pattern (order p) (last p)) (Fin (last p+1+order p)) :=
  (BlockRanks.extendRight (patternCandidates p)).trans (BlockRanks.finSum (last p+1) (order p))

def hostCount (p : Instance) : Nat := SequentialSlots.size (order p) (GraphVertexCodec.capacities p)

def hostCandidates (p : Instance) : WitnessEquiv (Σ i, labels p i) (Fin (hostCount p)) :=
  let e := fun i => GraphVertexCodec.castTypes (GraphVertexCodec.capacities_type p i)
  let coercions : WitnessEquiv (Σ i, labels p i) (Σ i : Fin (order p), Fin (GraphVertexCodec.capacities p i)) :=
    ⟨fun a => ⟨a.1,(e a.1).encode a.2⟩,fun a => ⟨a.1,(e a.1).decode a.2⟩,
      fun a => congrArg (Sigma.mk a.1) ((e a.1).decode_encode a.2),
      fun a => congrArg (Sigma.mk a.1) ((e a.1).encode_decode a.2)⟩
  coercions.trans (BlockRanks.orderedBlocks (order p) (GraphVertexCodec.capacities p))

def hostIds (p : Instance) : WitnessEquiv (Vertex (last p) (labels p)) (Fin (last p+1+hostCount p)) :=
  (BlockRanks.extendRight (hostCandidates p)).trans (BlockRanks.finSum (last p+1) (hostCount p))

def graph (p : Instance) : GraphMapRelations.Pair :=
  let source := patternIds p
  let target := hostIds p
  ⟨last p+1+order p,last p+1+hostCount p,
    fun a b => Edge (chosen p) (TypedIncidence.patternLinks (TableIncidence.needed p)) (source.decode a) (source.decode b),
    fun a b => Edge (chosen p) (TableIncidence.links p) (target.decode a) (target.decode b)⟩

abbrev Raw (p : Instance) := Pattern (order p) (last p) → Vertex (last p) (labels p)

def codec (p : Instance) : WitnessEquiv (Raw p) (Fin (graph p).sources → Fin (graph p).targets) :=
  GraphMapRelations.mapCodec (patternIds p) (hostIds p)

def homs (p : Instance) :=
  homWitnesses (chosen p) (TableIncidence.needed p) (TableIncidence.links p)
    (fun i j a b e => needed_order p i j (TableIncidence.links_needed p i j a b e))

theorem validity (mode : GraphMapRelations.Mode) (p : Instance) (f : Raw p) :
    Preserves (chosen p) (TableIncidence.needed p) (TableIncidence.links p) f ↔
      GraphMapRelations.Valid mode (graph p) ((codec p).encode f) := by
  let pat : WitnessEquiv (Pattern (order p) (last p)) (Fin (graph p).sources) := patternIds p
  let host : WitnessEquiv (Vertex (last p) (labels p)) (Fin (graph p).targets) := hostIds p
  have atImage (i : Fin (graph p).sources) : host.decode ((codec p).encode f i)=f (pat.decode i) :=
    host.decode_encode _
  constructor
  · intro preservesEdges
    let packed := (⟨f,preservesEdges⟩ :
      {map : Raw p // Preserves (chosen p) (TableIncidence.needed p) (TableIncidence.links p) map})
    let choices := ((homs p).decode packed).val
    have same : withValues choices=f := congrArg Subtype.val ((homs p).encode_decode packed)
    refine ⟨?_,?_,?_⟩
    · intro i j arc
      change Edge (chosen p) (TableIncidence.links p)
        (host.decode ((codec p).encode f i)) (host.decode ((codec p).encode f j))
      rw [atImage,atImage]
      exact preservesEdges _ _ arc
    · intro _ i j equal
      have reads := congrArg host.decode equal
      rw [atImage,atImage,← same] at reads
      have indices := congrArg pat.encode (injective_values choices _ _ reads)
      rw [pat.encode_decode i,pat.encode_decode j] at indices
      exact indices
    · intro _ i j arc
      change Edge (chosen p) (TableIncidence.links p)
        (host.decode ((codec p).encode f i)) (host.decode ((codec p).encode f j)) at arc
      rw [atImage,atImage,← same] at arc
      exact reflects_values (chosen p) _ _ (TableIncidence.links_needed p) choices _ _ arc
  · intro valid a b arc
    have source : (graph p).pattern (pat.encode a) (pat.encode b) := by
      change Edge (chosen p) (TypedIncidence.patternLinks (TableIncidence.needed p))
        (pat.decode (pat.encode a)) (pat.decode (pat.encode b))
      simpa only [pat.decode_encode] using arc
    have target := valid.1 (pat.encode a) (pat.encode b) source
    change Edge (chosen p) (TableIncidence.links p)
      (host.decode ((codec p).encode f (pat.encode a)))
      (host.decode ((codec p).encode f (pat.encode b))) at target
    rw [atImage,atImage,pat.decode_encode,pat.decode_encode] at target
    exact target

def witnesses (mode : GraphMapRelations.Mode) (p : Instance) (norm : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions problem p) (Solutions (GraphMapRelations.problem mode) (graph p)) :=
  (TableIncidence.entries p norm).trans
    (((WitnessEquiv.refl _).restrict _ _ (agree_iff p)).trans
      ((homs p).trans ((codec p).restrict _ _ (validity mode p))))

def edgeBit {s t : Nat} {V : Fin s → Type} (attach : Fin s → Nat × Nat)
    (links : ∀ i j, V i → V j → Bool) : Vertex t V → Vertex t V → Bool
  | .inl a,.inl b => b.val==a.val+1
  | .inl a,.inr b => a.val==(attach b.1).1
  | .inr a,.inl b => b.val==(attach a.1).2
  | .inr a,.inr b => links a.1 b.1 a.2 b.2

theorem edge_iff {s t : Nat} {V : Fin s → Type} (l : Layout s t) (attach : Fin s → Nat × Nat)
    (positions : ∀ i, attach i=((l.attachment i).1.val,(l.attachment i).2.val)) (rel : TypedSpine.Links V)
    (bits : ∀ i j, V i → V j → Bool) (truth : ∀ i j a b, bits i j a b=true ↔ rel i j a b)
    (a b : Vertex t V) : edgeBit attach bits a b=true ↔ Edge l rel a b := by
  cases a <;> cases b <;> simp [edgeBit,Edge,Fin.ext_iff,positions,truth]

theorem simple {s t k : Nat} {V : Fin s → Type} (l : Layout s t) (attach : Fin s → Nat × Nat)
    (positions : ∀ i, attach i=((l.attachment i).1.val,(l.attachment i).2.val)) (rel : TypedSpine.Links V)
    (bits : ∀ i j, V i → V j → Bool) (truth : ∀ i j a b, bits i j a b=true ↔ rel i j a b)
    (directed : ∀ i j a b, rel i j a b → (l.attachment i).1.val<(l.attachment j).1.val)
    (read : Fin k → Vertex t V) : GraphMapBits.Simple true (fun a b => edgeBit attach bits (read a) (read b)) :=
  ⟨fun i => Bool.eq_false_iff.mpr (fun found =>
    (Nat.lt_irrefl _) (increases directed ((edge_iff l attach positions rel bits truth _ _).mp found))),
    fun h => by contradiction⟩

def view (p : Instance) : GraphMapBits.View (graph p) :=
  let pat := Vector.ofFn (n := (graph p).sources) (patternIds p).decode
  let host := Vector.ofFn (n := (graph p).targets) (hostIds p).decode
  let coordinates := (OrderedAttachments.emittedPairs p.n p.tables.length).toArray
  let inside (i : Fin (order p)) : i.val < coordinates.size := by
    change i.val < (OrderedAttachments.emittedPairs p.n p.tables.length).toArray.size
    rw [List.size_toArray,OrderedAttachments.emitted_length]
    exact i.isLt
  let attach : Fin (order p) → Nat × Nat := fun i => coordinates[i.val]'(inside i)
  let geometry (i : Fin (order p)) :
      attach i=(((chosen p).attachment i).1.val,((chosen p).attachment i).2.val) := by
    simp only [attach,coordinates,List.getElem_toArray]
    rw [OrderedAttachments.emitted_get]
    change OrderedAttachments.pair p.n p.tables.length i =
      ((OrderedAttachments.pair p.n p.tables.length i).1,(OrderedAttachments.pair p.n p.tables.length i).2)
    rfl
  let need := fun i j (_ _ : Unit) => IncidenceDecisions.neededBit p i j
  let link := IncidenceDecisions.linksBit p
  let needTruth := fun i j (_ _ : Unit) => IncidenceDecisions.needed_iff p i j
  let linkTruth := IncidenceDecisions.links_iff p
  { directed := true
    pattern a b := edgeBit attach need pat[a.val] pat[b.val]
    host a b := edgeBit attach link host[a.val] host[b.val]
    pattern_spec a b := by
      rw [show pat[a.val]=(patternIds p).decode a from GraphMapBits.cached_apply _ _,
        show pat[b.val]=(patternIds p).decode b from GraphMapBits.cached_apply _ _]
      exact edge_iff _ _ geometry _ _ needTruth _ _
    host_spec a b := by
      rw [show host[a.val]=(hostIds p).decode a from GraphMapBits.cached_apply _ _,
        show host[b.val]=(hostIds p).decode b from GraphMapBits.cached_apply _ _]
      exact edge_iff _ _ geometry _ _ linkTruth _ _
    pattern_simple := simple _ _ geometry _ _ needTruth (fun i j _ _ e => needed_order p i j e) (fun i => pat[i.val])
    host_simple := simple _ _ geometry _ _ linkTruth
      (fun i j a b e => needed_order p i j (TableIncidence.links_needed p i j a b e)) (fun i => host[i.val]) }

def active (p : CSPCNF.finiteProblem.Instance) : Bool :=
  !CSPCNF.bad p.val.val && decide (1<order (ActiveTables.output p.val.val))

def result (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance) :
    Σ q : GraphMapData.Instance, WitnessEquiv (Solutions CSPCNF.finiteProblem p) (Solutions (GraphMapData.problem mode) q) :=
  if active p then
    let core := ActiveTables.output p.val.val
    let convert := (WitnessEquiv.refl _).restrict _ _ (ActiveTables.accepts p.val.val p.val.property p.property)
    let ordinary := witnesses mode core (ActiveTables.normal p.val.val p.val.property)
    ⟨GraphMapData.ofView (view core),convert.trans (ordinary.trans (GraphMapData.viewWitnesses mode _ (view core)))⟩
  else
    let original := GraphMapData.exactFinite mode
    ⟨original.map p,original.witnesses p⟩

def finite (mode : GraphMapRelations.Mode) :
    ParsimoniousReduction CSPCNF.finiteProblem (GraphMapData.problem mode) :=
  ⟨fun p => (result mode p).1,fun p => (result mode p).2⟩

def binary (mode : GraphMapRelations.Mode) :
    ParsimoniousReduction CSPCNF.binaryProblem (GraphMapData.problem mode) :=
  TableTyping.toFinite.trans (finite mode)

theorem count_eq (mode : GraphMapRelations.Mode) (p : CSPCNF.finiteProblem.Instance) :
    (GraphMapData.enumerate mode ((finite mode).map p)).values.length=
      (FiniteDomainTables.enumerate p.val.val).values.length := by
  let A := Solutions CSPCNF.finiteProblem p
  let equality : DecidableEq A := fun a b => Classical.propDecidable (a=b)
  letI : BEq A := ⟨fun a b => @decide (a=b) (equality a b)⟩
  letI : LawfulBEq A :=
    {eq_of_beq := fun {_ _} => @of_decide_eq_true _ (equality _ _),
      rfl := fun {a} => @decide_eq_true _ (equality a a) rfl}
  exact witness_count_eq ((finite mode).witnesses p).symm (GraphMapData.enumerate mode _) (FiniteDomainTables.enumerate _)

theorem sizes (p : Instance) :
    (graph p).sources=OrderedAttachments.startCount p.n p.tables.length+3+order p ∧
      (graph p).targets=OrderedAttachments.startCount p.n p.tables.length+3
        +((List.finRange p.n).map (fun i => (p.domain i).length)).sum
        +(p.tables.map (fun t => t.tuples.length)).sum := by
  have h := GraphVertexCodec.host_shape p
  change order p+3+hostCount p = order p+3+_+_ at h
  constructor
  · rfl
  · change last p+1+hostCount p=_
    unfold last
    omega

end NPFormal.OrderedGraphMap
