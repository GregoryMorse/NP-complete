import NPFormal.GraphMap.GraphVertexCodec
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.GraphMapRelations
open TypedSpine TypedIncidence FiniteDomainTables

inductive Mode where
  | homomorphism
  | subgraph
  | induced
  deriving DecidableEq

structure Pair where
  sources : Nat
  targets : Nat
  pattern : Fin sources → Fin sources → Prop
  host : Fin targets → Fin targets → Prop

def Valid (mode : Mode) (p : Pair) (f : Fin p.sources → Fin p.targets) : Prop :=
  (∀ a b,p.pattern a b → p.host (f a) (f b)) ∧
  (mode≠.homomorphism → ∀ a b,f a=f b → a=b) ∧
  (mode=.induced → ∀ a b,p.host (f a) (f b) → p.pattern a b)

def problem (mode : Mode) : Problem where
  Instance := Pair
  Witness p := Fin p.sources → Fin p.targets
  valid := Valid mode

def mapCodec {A B C D : Type} (source : WitnessEquiv A B) (target : WitnessEquiv C D) :
    WitnessEquiv (A → C) (B → D) where
  encode f b := target.encode (f (source.decode b))
  decode f a := target.decode (f (source.encode a))
  decode_encode f := by
    funext a
    simp only [source.decode_encode,target.decode_encode]
  encode_decode f := by
    funext b
    simp only [source.encode_decode,target.encode_decode]

def graph (p : Instance) : Pair :=
  let pattern := GraphVertexCodec.pattern (TableIncidence.order p)
  let host := GraphVertexCodec.host p
  ⟨GraphVertexCodec.patternSize (TableIncidence.order p),GraphVertexCodec.hostSize p,
    fun a b => Edge (patternLinks (TableIncidence.needed p)) (pattern.decode a) (pattern.decode b),
    fun a b => Edge (TableIncidence.links p) (host.decode a) (host.decode b)⟩

abbrev RawMap (p : Instance) :=
  Pattern (TableIncidence.order p) → Slot (TableIncidence.order p) (TableIncidence.labelType p)

def indices (p : Instance) : WitnessEquiv (RawMap p) (Fin (graph p).sources → Fin (graph p).targets) :=
  mapCodec (GraphVertexCodec.pattern (TableIncidence.order p)) (GraphVertexCodec.host p)

theorem forward (mode : Mode) (p : Instance) (f : RawMap p)
    (sound : Preserves (TableIncidence.needed p) (TableIncidence.links p) f) :
    Valid mode (graph p) ((indices p).encode f) := by
  let host := GraphVertexCodec.host p
  let slots := GraphVertexCodec.pattern (TableIncidence.order p)
  let raw := ((indices p).encode f)
  have encodeAt (a : Fin (graph p).sources) : host.decode (raw a)=f (slots.decode a) :=
    host.decode_encode _
  refine ⟨?_,?_,?_⟩
  · intro a b edge
    change Edge (TableIncidence.links p) (host.decode (raw a)) (host.decode (raw b))
    rw [encodeAt,encodeAt]
    exact sound _ _ edge
  · intro _ a b eq
    have matched := congrArg host.decode eq
    change host.decode (raw a)=host.decode (raw b) at matched
    rw [encodeAt,encodeAt] at matched
    have same := hom_injective ⟨f,sound⟩ _ _ matched
    have equal : slots.encode (slots.decode a)=slots.encode (slots.decode b) :=
      congrArg slots.encode same
    exact (slots.encode_decode a).symm.trans (equal.trans (slots.encode_decode b))
  · intro _ a b edge
    change Edge (TableIncidence.links p) (host.decode (raw a)) (host.decode (raw b)) at edge
    rw [encodeAt,encodeAt] at edge
    exact hom_induced (TableIncidence.links_needed p) ⟨f,sound⟩ _ _ edge

theorem backward (mode : Mode) (p : Instance) (f : RawMap p)
    (valid : Valid mode (graph p) ((indices p).encode f)) :
    Preserves (TableIncidence.needed p) (TableIncidence.links p) f := by
  let host := GraphVertexCodec.host p
  let slots := GraphVertexCodec.pattern (TableIncidence.order p)
  intro a b edge
  have source : (graph p).pattern (slots.encode a) (slots.encode b) := by
    change Edge (patternLinks (TableIncidence.needed p))
      (slots.decode (slots.encode a)) (slots.decode (slots.encode b))
    rw [slots.decode_encode,slots.decode_encode]
    exact edge
  have target := valid.1 (slots.encode a) (slots.encode b) source
  change Edge (TableIncidence.links p)
    (host.decode (host.encode (f (slots.decode (slots.encode a)))))
    (host.decode (host.encode (f (slots.decode (slots.encode b))))) at target
  simpa only [host.decode_encode,slots.decode_encode] using target

def witnesses (mode : Mode) (p : Instance) (norm : HiddenTableLayout.Normalized p) :
    WitnessEquiv (Solutions FiniteDomainTables.problem p) (Solutions (problem mode) (graph p)) :=
  (TableIncidence.witnesses p norm).trans
    ((indices p).restrict _ _ (fun f => ⟨forward mode p f,backward mode p f⟩))

end NPFormal.GraphMapRelations
