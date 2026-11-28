import DeletionAsymmetricPorts
import DeletionCoverGuard
import DeletionFiniteLabels
import NPFormal.Composition
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortRaw
open TightCoverBudget DeletionAsymmetricPorts
open DeletionFan (Fan)
open DeletionPorts (Direction directions direction_member)

def vertices {n : Nat} {p : Fan n} (l : Layout p) : List (Vertex l) :=
  ((List.finRange n).flatMap (fun i => [.entry i,.exit i])) ++
    (directions p).flatMap (fun d => (List.finRange (l.detours d)).map (fun j => .detour ⟨d,j⟩))

def arcs {n : Nat} {p : Fan n} (l : Layout p) : List (Arc l) :=
  (List.finRange n).map Arc.internal ++ auxArcs l

theorem vertex_member {n : Nat} {p : Fan n} (l : Layout p) (v : Vertex l) : v∈vertices l := by
  apply List.mem_append.mpr
  cases v with
  | entry i => exact Or.inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp⟩)
  | exit i => exact Or.inl (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,by simp⟩)
  | detour d => exact Or.inr (List.mem_flatMap.mpr ⟨d.1,direction_member p d.1,
      List.mem_map.mpr ⟨d.2,List.mem_finRange _,rfl⟩⟩)

theorem first_member {n : Nat} {p : Fan n} (l : Layout p) (d : Path l) : Arc.first d∈auxArcs l := by
  apply List.mem_flatMap.mpr
  exact ⟨d.1,direction_member p d.1,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨d.2,List.mem_finRange _,by simp⟩))⟩

theorem last_member {n : Nat} {p : Fan n} (l : Layout p) (d : Path l) : Arc.last d∈auxArcs l := by
  apply List.mem_flatMap.mpr
  exact ⟨d.1,direction_member p d.1,List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
    ⟨d.2,List.mem_finRange _,by simp⟩))⟩

theorem direct_member {n : Nat} {p : Fan n} (l : Layout p) (d : Direction p) (present : l.direct d=true) :
    Arc.direct d present∈auxArcs l := by
  apply List.mem_flatMap.mpr
  exact ⟨d,direction_member p d,List.mem_append.mpr (Or.inl (by simp [directArcs,present]))⟩

theorem arc_member {n : Nat} {p : Fan n} (l : Layout p) (e : Arc l) : e∈arcs l := by
  apply List.mem_append.mpr
  cases e with
  | internal i => exact Or.inl (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)
  | direct d h => exact Or.inr (direct_member l d h)
  | first d => exact Or.inr (first_member l d)
  | last d => exact Or.inr (last_member l d)

abbrev RawMask {m : Nat} (raw : Edges m) := Fin raw.length → Bool

structure Shape {n m : Nat} {p : Fan n} (l : Layout p) (raw : Edges m)
    (vertexID : Vertex l → Fin m) (arcID : Arc l → Fin raw.length) : Prop where
  vertexLabels : DeletionFiniteLabels.Certified (vertices l) vertexID
  arcLabels : DeletionFiniteLabels.Certified (arcs l) arcID
  endpoint : ∀ a,raw.get (arcID a)=(vertexID (start a),vertexID (finish a))

def checkShape {n m : Nat} {p : Fan n} (l : Layout p) (raw : Edges m)
    (vertexID : Vertex l → Fin m) (arcID : Arc l → Fin raw.length) : Bool :=
  DeletionFiniteLabels.check (vertices l) vertexID && DeletionFiniteLabels.check (arcs l) arcID &&
    ((arcs l).all fun a => decide (raw.get (arcID a)=(vertexID (start a),vertexID (finish a))))

theorem checked_shape {n m : Nat} {p : Fan n} (l : Layout p) (raw : Edges m)
    (vertexID : Vertex l → Fin m) (arcID : Arc l → Fin raw.length) (ok : checkShape l raw vertexID arcID=true) :
    Shape l raw vertexID arcID := by
  obtain ⟨labels,edges⟩ := (Bool.and_eq_true _ _).mp ok
  obtain ⟨vs,es⟩ := (Bool.and_eq_true _ _).mp labels
  exact ⟨DeletionFiniteLabels.check_sound _ _ vs,DeletionFiniteLabels.check_sound _ _ es,
    fun a => of_decide_eq_true (List.all_eq_true.mp edges a (arc_member l a))⟩

inductive RawWalk {m : Nat} (raw : Edges m) (mask : RawMask raw) : Fin m → Fin m → Prop where
  | step (i : Fin raw.length) (retained : mask i=false) : RawWalk raw mask (raw.get i).1 (raw.get i).2
  | append {a b c : Fin m} : RawWalk raw mask a b → RawWalk raw mask b c → RawWalk raw mask a c

def RawDAG {m : Nat} (raw : Edges m) (mask : RawMask raw) : Prop := ∀ v,¬RawWalk raw mask v v

def vertexEquiv {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a) : WitnessEquiv (Vertex l) (Fin m) :=
  DeletionFiniteLabels.equiv shape.vertexLabels (vertex_member l)

def arcEquiv {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a) : WitnessEquiv (Arc l) (Fin raw.length) :=
  DeletionFiniteLabels.equiv shape.arcLabels (arc_member l)

theorem walk_to_raw {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a)
    {mask : RawMask raw} {x y : Vertex l} (walk : Walk l (mask ∘ a) x y) : RawWalk raw mask (v x) (v y) := by
  induction walk with
  | step edge kept =>
    have step := RawWalk.step (raw:=raw) (mask:=mask) (a edge) kept
    rw [shape.endpoint edge] at step
    exact step
  | append _ _ first last => exact RawWalk.append first last

theorem walk_from_raw {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a)
    {mask : RawMask raw} {x y : Fin m} (walk : RawWalk raw mask x y) :
    Walk l (mask ∘ a) ((vertexEquiv shape).decode x) ((vertexEquiv shape).decode y) := by
  let vert := vertexEquiv shape
  let edge := arcEquiv shape
  induction walk with
  | step i retained =>
    let original := edge.decode i
    have slot : a original=i := edge.encode_decode i
    have ends := shape.endpoint original
    rw [slot] at ends
    have left : vert.decode (raw.get i).1= start original :=
      (congrArg vert.decode (congrArg Prod.fst ends)).trans (vert.decode_encode _)
    have right : vert.decode (raw.get i).2=finish original :=
      (congrArg vert.decode (congrArg Prod.snd ends)).trans (vert.decode_encode _)
    change Walk l (mask ∘ a) (vert.decode (raw.get i).1) (vert.decode (raw.get i).2)
    rw [left,right]
    exact Walk.step original (by change mask (a original)=false; rw [slot]; exact retained)
  | append _ _ first last => exact Walk.append first last

theorem dag_iff {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a) (mask : RawMask raw) :
    RawDAG raw mask ↔ DAG l (mask ∘ a) :=
  ⟨fun dag i loop => dag (v i) (walk_to_raw shape loop),
    fun dag i loop => dag ((vertexEquiv shape).decode i) (walk_from_raw shape loop)⟩

theorem cut_count {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a) (mask : RawMask raw) :
    selectedCount (core (mask ∘ a))+ (deletedAux l (mask ∘ a)).length=selectedCount mask := by
  have equality := DeletionFiniteLabels.count shape.arcLabels mask
  change selectedCount (fun i : Fin n => mask (a (.internal i)))+
    (deletedAux l (mask ∘ a)).length=selectedCount mask
  simpa only [arcs,List.filter_append,List.filter_map,List.length_append,List.length_map,
    selectedCount,deletedAux,Function.comp_def] using equality

def RawWords {m : Nat} (raw : Edges m) (budget : Nat) :=
  {w : RawMask raw // RawDAG raw w ∧ selectedCount w≤budget}

theorem checked_cover_view {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a) (budget : Nat)
    (guard : DeletionCoverGuard.Guard (costs l) budget) (mask : RawMask raw) :
    (RawDAG raw mask ∧ selectedCount mask≤budget) ↔
      (covers p.edges (fun i => mask (a (.internal i))) ∧ selectedCount mask≤budget) := by
  have equivalent := DeletionCoverGuard.accepted_iff (costs l) budget guard (core (mask ∘ a))
    (deletedAux l (mask ∘ a)).length (DAG l (mask ∘ a)) (weighted_charges l _) (cover_acyclic l _)
  rw [cut_count shape mask,← dag_iff shape mask] at equivalent
  exact equivalent

def witnesses {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a) (budget : Nat)
    (guard : DeletionCoverGuard.Guard (costs l) budget) :
    WitnessEquiv (RawWords raw budget) {w // covers p.edges (fun i => w (a (.internal i))) ∧ selectedCount w≤budget} :=
  (WitnessEquiv.refl (RawMask raw)).restrict _ _ (checked_cover_view shape budget guard)

theorem tight_aux_false {n m q : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a)
    (partition : DeletionCliqueAdapters.Partition (costs l) q) (w : RawWords raw (n-q))
    (aux : Arc l) (member : aux∈auxArcs l) : w.val (a aux)=false := by
  have valid := (dag_iff shape w.val).mp w.property.1
  have budget : selectedCount (core (w.val ∘ a))+(deletedAux l (w.val ∘ a)).length≤n-q :=
    (cut_count shape w.val).symm ▸ w.property.2
  have fuel := (DeletionCliqueAdapters.weighted_core (costs l) partition _ _ (weighted_charges l _ valid) budget).2
  apply Bool.eq_false_iff.mpr
  intro yes
  have found : aux∈deletedAux l (w.val ∘ a) := List.mem_filter.mpr ⟨member,yes⟩
  have positive := List.length_pos_of_mem found
  omega

def pullMask {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a) :
    WitnessEquiv (RawMask raw) (Arc l → Bool) where
  encode mask := mask ∘ a
  decode mask := mask ∘ (arcEquiv shape).decode
  decode_encode mask := funext (fun j => congrArg mask ((arcEquiv shape).encode_decode j))
  encode_decode mask := funext (fun j => congrArg mask ((arcEquiv shape).decode_encode j))

def accepted {n : Nat} {p : Fan n} (l : Layout p) (budget : Nat) (w : Arc l → Bool) : Prop :=
  DAG l w ∧ selectedCount (core w)+(deletedAux l w).length≤budget

def typedWitnesses {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a) (budget : Nat) :
    WitnessEquiv (RawWords raw budget) {w // accepted l budget w} :=
  (pullMask shape).restrict _ _ (fun w => and_congr (dag_iff shape w)
    (by
      change selectedCount w≤budget ↔ selectedCount (core (w ∘ a))+(deletedAux l (w ∘ a)).length≤budget
      rw [cut_count shape w]))

def extend {n : Nat} {p : Fan n} {l : Layout p} (w : Fin n → Bool) : Arc l → Bool
  | .internal i => w i
  | .direct _ _ | .first _ | .last _ => false

theorem extension_aux_empty {n : Nat} {p : Fan n} {l : Layout p} (w : Fin n → Bool) :
    deletedAux l (extend w)=[] := by
  unfold deletedAux
  apply List.filter_eq_nil_iff.mpr
  intro arc member
  obtain ⟨direction,_,fromDirection⟩ := List.mem_flatMap.mp member
  rcases List.mem_append.mp fromDirection with direct | detour
  · by_cases h : l.direct direction=true
    · have isDirect : arc=.direct direction h := by simpa [directArcs,h] using direct
      simp [isDirect,extend]
    · simp [directArcs,h] at direct
  · obtain ⟨j,_,isDetour⟩ := List.mem_flatMap.mp detour
    simp at isDetour
    rcases isDetour with rfl | rfl <;> simp [extend]

theorem cleared_aux {n : Nat} {p : Fan n} {l : Layout p} (w : Arc l → Bool)
    (empty : (deletedAux l w).length=0) : extend (core w)=w := by
  have clear (a : Arc l) (member : a∈auxArcs l) : w a=false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have hit : a∈deletedAux l w := List.mem_filter.mpr ⟨member,yes⟩
    have nonzero := List.length_pos_of_mem hit
    omega
  funext a
  cases a with
  | internal _ => rfl
  | direct d h => exact (clear _ (direct_member l d h)).symm
  | first d => exact (clear _ (first_member l d)).symm
  | last d => exact (clear _ (last_member l d)).symm

theorem tight_typed {n q : Nat} {p : Fan n} (l : Layout p)
    (partition : DeletionCliqueAdapters.Partition (costs l) q) (w : Arc l → Bool) :
    accepted l (n-q) w ↔ DeletionCliqueAdapters.Core (q:=q) (costs l) (core w) ∧ w=extend (core w) := by
  constructor
  · intro ⟨dag,budget⟩
    have exact := DeletionCliqueAdapters.weighted_core (costs l) partition _ _ (weighted_charges l w dag) budget
    exact ⟨exact.1,(cleared_aux w exact.2).symm⟩
  · rintro ⟨⟨cover,spent⟩,form⟩
    refine ⟨cover_acyclic l w cover,?_⟩
    have empty : deletedAux l w=[] := form.symm ▸ extension_aux_empty (core w)
    simpa only [empty,List.length_nil,Nat.add_zero] using Nat.le_of_eq spent

def tightWitnesses {n m q : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (shape : Shape l raw v a)
    (partition : DeletionCliqueAdapters.Partition (costs l) q) :
    WitnessEquiv (RawWords raw (n-q)) {w // DeletionCliqueAdapters.Core (q:=q) (costs l) w} :=
  (typedWitnesses shape (n-q)).trans
    (DeletionCliqueAdapters.codec _ _ extend core (fun _ => rfl) (tight_typed l partition)).symm

end NPFormal.DeletionPortRaw
