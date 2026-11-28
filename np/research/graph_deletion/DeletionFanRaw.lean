import DeletionCoverGuard
import DeletionGraphRelabel
import DeletionFanCutTransport
import DeletionFiniteLabels
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanRaw
open TightCoverBudget DeletionFan
open DeletionGraphRelabel (Relabel cycles_iff colors_iff)

abbrev rawAdjacent {n : Nat} (es : Edges n) (a b : Fin n) : Prop := (a,b)∈es ∨ (b,a)∈es

def namedEdges {n m : Nat} (p : Fan n) (label : Vertex p → Fin m) : Edges m :=
  (emittedEdges p).map (fun (a,b) => (label a,label b))

structure Shape {n m : Nat} (p : Fan n) (raw : Edges m) (label : Vertex p → Fin m) : Prop where
  distinct : ((emittedVertices p).map label).Nodup
  complete : ∀ v,v∈(emittedVertices p).map label
  soundEdges : ∀ e∈namedEdges p label,rawAdjacent raw e.1 e.2
  completeEdges : ∀ e∈raw,rawAdjacent (namedEdges p label) e.1 e.2

def checkShape {n m : Nat} (p : Fan n) (raw : Edges m) (label : Vertex p → Fin m) : Bool :=
  let vertices := (emittedVertices p).map label
  let edges := namedEdges p label
  decide vertices.Nodup && ((List.finRange m).all fun v => decide (v∈vertices)) &&
    (edges.all fun (a,b) => decide ((a,b)∈raw ∨ (b,a)∈raw)) &&
    (raw.all fun (a,b) => decide ((a,b)∈edges ∨ (b,a)∈edges))

theorem check_shape_iff {n m : Nat} (p : Fan n) (raw : Edges m) (label : Vertex p → Fin m) :
    checkShape p raw label=true ↔ Shape p raw label := by
  simp only [checkShape,Bool.and_eq_true,List.all_eq_true,List.mem_finRange,forall_const,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨distinct,complete⟩,sound⟩,full⟩
    exact ⟨distinct,complete,fun ⟨_,_⟩ h => sound _ h,fun ⟨_,_⟩ h => full _ h⟩
  · intro ok
    exact ⟨⟨⟨ok.distinct,ok.complete⟩,fun ⟨_,_⟩ h => ok.soundEdges _ h⟩,
      fun ⟨_,_⟩ h => ok.completeEdges _ h⟩

theorem certifiedLabels {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) : DeletionFiniteLabels.Certified (emittedVertices p) label :=
  ⟨shape.distinct,shape.complete⟩

theorem labels_injective {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) : Function.Injective label :=
  DeletionFiniteLabels.injective (certifiedLabels shape) (DeletionFanCutTransport.members p)

def inverseLabel {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) (v : Fin m) : {u // label u=v} :=
  DeletionFiniteLabels.find (certifiedLabels shape) v

def vertexLabels {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) : WitnessEquiv (Vertex p) (Fin m) where
  encode := label
  decode v := (inverseLabel shape v).val
  decode_encode u := labels_injective shape (inverseLabel shape (label u)).property
  encode_decode v := (inverseLabel shape v).property

theorem edges_from_shape {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) (a b : Vertex p) : adjacent p a b ↔ rawAdjacent raw (label a) (label b) := by
  have fromNamed (u v : Vertex p) (hit : (label u,label v)∈namedEdges p label) : (u,v)∈emittedEdges p := by
    obtain ⟨⟨x,y⟩,member,eq⟩ := List.mem_map.mp hit
    have xEq := labels_injective shape (congrArg Prod.fst eq)
    have yEq := labels_injective shape (congrArg Prod.snd eq)
    exact xEq ▸ yEq ▸ member
  constructor
  · intro link
    rcases (emitted_adjacency p a b).mpr link with forward | backward
    · exact shape.soundEdges (label a,label b) (List.mem_map.mpr ⟨(a,b),forward,rfl⟩)
    · rcases shape.soundEdges (label b,label a) (List.mem_map.mpr ⟨(b,a),backward,rfl⟩) with h | h
      · exact Or.inr h
      · exact Or.inl h
  · intro link
    apply (emitted_adjacency p a b).mp
    have typed : rawAdjacent (namedEdges p label) (label a) (label b) := by
      rcases link with ab | ba
      · exact shape.completeEdges _ ab
      · exact Or.symm (shape.completeEdges _ ba)
    exact typed.imp (fromNamed a b) (fromNamed b a)

def relabel {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) : Relabel (adjacent p) (rawAdjacent raw) where
  labels := vertexLabels shape
  edges := edges_from_shape shape

theorem deletion_count {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) (w : Fin m → Bool) :
    DeletionFanCutTransport.cuts p (w ∘ label)=selectedCount w :=
  DeletionFiniteLabels.count (certifiedLabels shape) w

def rawOK {m : Nat} (raw : Edges m) (mode : Mode) (w : Fin m → Bool) : Prop :=
  match mode with
  | .forest => ¬Nonempty (Cycle (rawAdjacent raw) w)
  | .oddCycle => Bipartite (rawAdjacent raw) w

theorem graph_ok_iff {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) (mode : Mode) (w : Fin m → Bool) :
    acceptsGraph p mode (w ∘ label) ↔ rawOK raw mode w := by
  cases mode
  · exact not_congr (cycles_iff (relabel shape) w)
  · exact colors_iff (relabel shape) w

/-- A valid label and edge certificate transports the graph-only cover
    test to the original deletion slots, including any slack-budget cuts. -/
theorem checked_cover_view {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) (mode : Mode) (budget : Nat) (guard : DeletionCoverGuard.Guard p budget)
    (w : Fin m → Bool) :
    (rawOK raw mode w ∧ selectedCount w≤budget) ↔
      (covers p.edges (fun v => w (label (.inl v))) ∧ selectedCount w≤budget) := by
  have cost := deletion_count shape w
  rw [DeletionFanCutTransport.cut_size] at cost
  have core := DeletionCoverGuard.fan_accepted_iff p budget guard mode (w ∘ label)
  change (acceptsGraph p mode (w ∘ label) ∧ _≤budget) ↔ (covers p.edges _ ∧ _≤budget) at core
  rw [graph_ok_iff shape mode w,cost] at core
  exact core

abbrev RawWords {m : Nat} (raw : Edges m) (mode : Mode) (budget : Nat) :=
  {w // rawOK raw mode w ∧ selectedCount w≤budget}

def rawMasks {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) : WitnessEquiv (Fin m → Bool) (Vertex p → Bool) where
  encode w := w ∘ label
  decode w := w ∘ (vertexLabels shape).decode
  decode_encode w := funext (fun v => congrArg w ((vertexLabels shape).encode_decode v))
  encode_decode w := funext (fun v => congrArg w ((vertexLabels shape).decode_encode v))

def rawWitnesses {n m : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) (mode : Mode) (budget : Nat) :
    WitnessEquiv (RawWords raw mode budget) {w // accepts p mode budget w} :=
  (rawMasks shape).restrict _ _ (fun w => by
    change (rawOK raw mode w ∧ selectedCount w≤budget) ↔
      (acceptsGraph p mode (w ∘ label) ∧ selectedCount (coreMask (w ∘ label))+
        (deletedAux p (w ∘ label)).length≤budget)
    rw [graph_ok_iff shape mode w,← DeletionFanCutTransport.cut_size,deletion_count shape w])

/-- Tight clients may eliminate every satellite bit by reconstructing it
    as false. The codec works on original graph labels. -/
def tightWitnesses {n m q : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) (partition : DeletionCliqueAdapters.Partition p q) (mode : Mode) :
    WitnessEquiv (RawWords raw mode (n-q)) {w // DeletionCliqueAdapters.Core (q:=q) p w} :=
  (rawWitnesses shape mode (n-q)).trans (DeletionCliqueAdapters.fanWitnesses p partition mode).symm

theorem tight_optional_false {n m q : Nat} {p : Fan n} {raw : Edges m} {label : Vertex p → Fin m}
    (shape : Shape p raw label) (partition : DeletionCliqueAdapters.Partition p q) (mode : Mode)
    (w : RawWords raw mode (n-q)) (s : Satellite p) : w.val (label (.inr s))=false := by
  let typed := (rawWitnesses shape mode (n-q)).encode w
  have word : typed.val (.inr s)=false := by
    rw [((DeletionCliqueAdapters.fan_exact p partition mode _).mp typed.property).2]
    rfl
  exact word

end NPFormal.DeletionFanRaw
