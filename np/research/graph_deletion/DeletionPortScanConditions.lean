import DeletionPortShapeInventory
import DeletionGuardedPortMinimum
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortScanConditions
open TightCoverBudget (Edges)
open DeletionFan (Fan edge edge_member)
open DeletionAsymmetricPorts (Layout Vertex Arc Path start finish costs width)
open DeletionPorts (Direction origin destination)
open DeletionPortRaw (Shape vertexEquiv)
open DeletionPortParser (pairs layout vertexName arcName used incoming outgoing proposedFan connector)
open DeletionPortShapeInventory (link_iff)

abbrev PortShape {m : Nat} (raw : Edges m) (live : 0 < raw.length) :=
  Shape (layout raw) raw (vertexName raw) (arcName raw live)

def entry {m : Nat} (raw : Edges m) (i : Fin (pairs raw).length) : Fin m := vertexName raw (.entry i)

def exit {m : Nat} (raw : Edges m) (i : Fin (pairs raw).length) : Fin m := vertexName raw (.exit i)

theorem used_iff {m : Nat} (raw : Edges m) (v : Fin m) :
    used (pairs raw) v = true ↔ ∃ i, v = entry raw i ∨ v = exit raw i := by
  rw [used,List.any_eq_true]
  constructor
  · rintro ⟨p,member,hit⟩
    obtain ⟨i,fit,index⟩ := List.mem_iff_getElem.mp member
    let j : Fin (pairs raw).length := ⟨i,fit⟩
    have same : (pairs raw).get j = p := index
    refine ⟨j,?_⟩
    change v = ((pairs raw).get j).1 ∨ v = ((pairs raw).get j).2
    rw [same]
    exact of_decide_eq_true hit
  · rintro ⟨i,hit⟩
    exact ⟨(pairs raw).get i,List.get_mem _ _,decide_eq_true hit⟩

theorem detour_unused {m : Nat} (raw : Edges m) (d : Path (layout raw)) :
    used (pairs raw) (vertexName raw (.detour d)) = false := by
  change used (pairs raw) ((DeletionPortParser.detourNames raw d.1).get d.2) = false
  exact ((DeletionPortRecognition.detour_iff raw _ _ _).mp (List.get_mem _ _)).1

theorem unique_ports {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live) :
    Function.Injective (entry raw) ∧ Function.Injective (exit raw) ∧ ∀ i j, entry raw i ≠ exit raw j := by
  refine ⟨?_,?_,?_⟩
  · intro i j h
    exact Vertex.entry.inj ((vertexEquiv valid).encode_injective h)
  · intro i j h
    exact Vertex.exit.inj ((vertexEquiv valid).encode_injective h)
  · intro i j h
    have same : (Vertex.entry i : Vertex (layout raw)) = .exit j := (vertexEquiv valid).encode_injective h
    cases same

theorem separate_ends {n : Nat} (p : Fan n) (d : Direction p) : origin p d ≠ destination p d := by
  obtain ⟨i,side⟩ := d
  have different := p.loopless (edge p i) (edge_member p i)
  cases side
  · exact different
  · exact Ne.symm different

theorem into_detour {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (valid : Shape l raw v a) (d : Path l) (u : Fin m) :
    (u,v (.detour d)) ∈ raw ↔ u = v (.exit (origin p d.1)) := by
  constructor
  · intro link
    obtain ⟨arc,source,target⟩ := (link_iff valid _ _).mp link
    have atDetour : finish arc = .detour d := (vertexEquiv valid).encode_injective target
    cases arc with
    | internal i => cases atDetour
    | direct side present => cases atDetour
    | last path => cases atDetour
    | first path =>
      have same : path = d := Vertex.detour.inj atDetour
      subst path
      exact source.symm
  · intro label
    exact (link_iff valid _ _).mpr ⟨.first d,label.symm,rfl⟩

theorem out_of_detour {n m : Nat} {p : Fan n} {l : Layout p} {raw : Edges m}
    {v : Vertex l → Fin m} {a : Arc l → Fin raw.length} (valid : Shape l raw v a) (d : Path l) (w : Fin m) :
    (v (.detour d),w) ∈ raw ↔ w = v (.entry (destination p d.1)) := by
  constructor
  · intro link
    obtain ⟨arc,source,target⟩ := (link_iff valid _ _).mp link
    have atDetour : start arc = .detour d := (vertexEquiv valid).encode_injective source
    cases arc with
    | internal i => cases atDetour
    | direct side present => cases atDetour
    | first path => cases atDetour
    | last path =>
      have same : path = d := Vertex.detour.inj atDetour
      subst path
      exact target.symm
  · intro label
    exact (link_iff valid _ _).mpr ⟨.last d,rfl,label.symm⟩

private theorem single {A : Type} {xs : List A} {x : A} (unique : xs.Nodup)
    (mem : ∀ a, a ∈ xs ↔ a = x) : xs = [x] := by
  cases xs with
  | nil => exact False.elim (List.not_mem_nil ((mem x).mpr rfl))
  | cons a rest =>
    have head : a = x := (mem a).mp List.mem_cons_self
    subst a
    cases rest with
    | nil => rfl
    | cons b tail =>
      have same : b = x := (mem b).mp (List.mem_cons_of_mem _ List.mem_cons_self)
      subst b
      exact False.elim ((List.nodup_cons.mp unique).1 List.mem_cons_self)

theorem unused_path {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (v : Fin m) (unused : used (pairs raw) v = false) :
    ∃ i j, i ≠ j ∧ incoming raw v = [exit raw i] ∧ outgoing raw v = [entry raw j] := by
  let name := vertexEquiv valid
  have named := name.encode_decode v
  change vertexName raw (name.decode v) = v at named
  cases found : name.decode v with
  | entry i =>
    rw [found] at named
    have usedNow := (used_iff raw v).mpr ⟨i,Or.inl named.symm⟩
    simp [unused] at usedNow
  | exit i =>
    rw [found] at named
    have usedNow := (used_iff raw v).mpr ⟨i,Or.inr named.symm⟩
    simp [unused] at usedNow
  | detour d =>
    rw [found] at named
    refine ⟨origin (proposedFan raw) d.1,destination (proposedFan raw) d.1,
      separate_ends (proposedFan raw) d.1, ?_, ?_⟩
    · apply single ((List.nodup_finRange _).filter _)
      intro u
      change u ∈ incoming raw v ↔ _
      rw [DeletionPortSeeds.incoming_mem,← named]
      exact into_detour valid d u
    · apply single ((List.nodup_finRange _).filter _)
      intro w
      change w ∈ outgoing raw v ↔ _
      rw [DeletionPortSeeds.outgoing_mem,← named]
      exact out_of_detour valid d w

theorem direct_to_entry {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (i : Fin (pairs raw).length) (v : Fin m) (occupied : used (pairs raw) v = true)
    (arc : v ∈ outgoing raw (exit raw i)) : ∃ j, i ≠ j ∧ v = entry raw j := by
  obtain ⟨e,src,dst⟩ := (link_iff valid _ _).mp ((DeletionPortSeeds.outgoing_mem _ _ _).mp arc)
  have starts : start e = .exit i := (vertexEquiv valid).encode_injective src
  cases e with
  | internal j => cases starts
  | last d => cases starts
  | first d =>
    have unused := detour_unused raw d
    change used (pairs raw) (vertexName raw (finish (.first d))) = false at unused
    rw [dst,occupied] at unused
    cases unused
  | direct d present =>
    have iIsOrigin : origin (proposedFan raw) d = i := Vertex.exit.inj starts
    exact ⟨destination (proposedFan raw) d,iIsOrigin ▸ separate_ends _ d,dst.symm⟩

theorem direction_of_connector {m : Nat} (raw : Edges m) {i j : Fin (pairs raw).length}
    (different : i ≠ j) (found : connector raw i j = true) :
    ∃ d : Direction (proposedFan raw), origin (proposedFan raw) d = i ∧ destination (proposedFan raw) d = j := by
  by_cases order : i < j
  · have member := (DeletionPortRecognition.base_iff raw i j).mpr ⟨order,Or.inl found⟩
    obtain ⟨k,fit,atEdge⟩ := List.mem_iff_getElem.mp member
    exact ⟨(⟨k,fit⟩,false),congrArg Prod.fst atEdge,congrArg Prod.snd atEdge⟩
  · have neq : i.val ≠ j.val := fun same => different (Fin.ext same)
    have notBefore : ¬ i.val < j.val := order
    have reverse : j < i := show j.val < i.val from by omega
    have member := (DeletionPortRecognition.base_iff raw j i).mpr ⟨reverse,Or.inr found⟩
    obtain ⟨k,fit,atEdge⟩ := List.mem_iff_getElem.mp member
    exact ⟨(⟨k,fit⟩,true),congrArg Prod.snd atEdge,congrArg Prod.fst atEdge⟩

theorem direction_live {m : Nat} (raw : Edges m) (d : Direction (proposedFan raw)) :
    0 < width (layout raw) d ↔ connector raw (origin (proposedFan raw) d) (destination (proposedFan raw) d) = true := by
  let i := origin (proposedFan raw) d
  let j := destination (proposedFan raw) d
  change 0 < (DeletionPortParser.direct raw i j).toNat + (DeletionPortParser.detoursAt raw i j).length ↔
    connector raw i j = true
  cases direct : DeletionPortParser.direct raw i j <;> cases detours : DeletionPortParser.detoursAt raw i j <;>
    simp [connector,direct,detours] <;> omega

theorem detour_scan_iff {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (i j : Fin (pairs raw).length) (v : Fin m) :
    v ∈ DeletionPortParser.detoursAt raw i j ↔
      used (pairs raw) v = false ∧ incoming raw v = [exit raw i] ∧ outgoing raw v = [entry raw j] := by
  rw [DeletionPortRecognition.detour_iff]
  change (used (pairs raw) v = false ∧ (exit raw i,v) ∈ raw ∧ (v,entry raw j) ∈ raw) ↔ _
  constructor
  · rintro ⟨unused,left,right⟩
    obtain ⟨u,w,_,ins,outs⟩ := unused_path raw valid v unused
    have predecessor := (DeletionPortSeeds.incoming_mem _ _ _).mpr left
    have successor := (DeletionPortSeeds.outgoing_mem _ _ _).mpr right
    rw [ins] at predecessor
    rw [outs] at successor
    rw [← List.mem_singleton.mp predecessor] at ins
    rw [← List.mem_singleton.mp successor] at outs
    exact ⟨unused,ins,outs⟩
  · rintro ⟨unused,ins,outs⟩
    exact ⟨unused,(DeletionPortSeeds.incoming_mem _ _ _).mp (ins.symm ▸ List.mem_singleton_self _),
      (DeletionPortSeeds.outgoing_mem _ _ _).mp (outs.symm ▸ List.mem_singleton_self _)⟩

def scannedDetours {m : Nat} (raw : Edges m) (i j : Fin (pairs raw).length) : List (Fin m) :=
  (List.finRange m).filter fun v => !(used (pairs raw) v) &&
    decide (incoming raw v = [exit raw i] ∧ outgoing raw v = [entry raw j])

theorem detour_tape {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (i j : Fin (pairs raw).length) : DeletionPortParser.detoursAt raw i j = scannedDetours raw i j := by
  unfold DeletionPortParser.detoursAt scannedDetours
  apply congrArg (fun test => (List.finRange m).filter test)
  funext v
  let first := !(used (pairs raw) v) && decide ((exit raw i,v) ∈ raw ∧ (v,entry raw j) ∈ raw)
  let second := !(used (pairs raw) v) &&
    decide (incoming raw v = [exit raw i] ∧ outgoing raw v = [entry raw j])
  change first = second
  have equivalent : first = true ↔ second = true := by
    have negative : (!(used (pairs raw) v)) = true ↔ used (pairs raw) v = false := by
      cases used (pairs raw) v <;> simp
    simp only [first,second,Bool.and_eq_true,decide_eq_true_eq,negative]
    exact (DeletionPortRecognition.detour_iff raw i j v).symm.trans (detour_scan_iff raw valid i j v)
  cases a : first <;> cases b : second <;> simp [a,b] at equivalent ⊢

theorem width_count {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (d : Direction (proposedFan raw)) :
    let i := origin (proposedFan raw) d
    let j := destination (proposedFan raw) d
    width (layout raw) d = (decide ((exit raw i,entry raw j) ∈ raw)).toNat + (scannedDetours raw i j).length := by
  let i := origin (proposedFan raw) d
  let j := destination (proposedFan raw) d
  change (decide ((exit raw i,entry raw j) ∈ raw)).toNat + (DeletionPortParser.detoursAt raw i j).length = _
  rw [detour_tape raw valid i j]

theorem widths_reciprocal {m : Nat} (raw : Edges m) (k : Nat) (admitted : DeletionPortRecognition.widths raw k)
    (i j : Fin (pairs raw).length) (different : i ≠ j) (found : connector raw i j = true) :
    connector raw j i = true := by
  obtain ⟨⟨b,side⟩,src,dst⟩ := direction_of_connector raw different found
  have positive := DeletionGuardedPortMinimum.positive (costs (layout raw)) k b
  have both : 1 ≤ (costs (layout raw)).width b := Nat.le_trans positive (admitted b)
  change 1 ≤ min (width (layout raw) (b,false)) (width (layout raw) (b,true)) at both
  cases side
  · have other := (direction_live raw (b,true)).mp (Nat.le_trans both (Nat.min_le_right _ _))
    rw [←dst,←src]
    exact other
  · have other := (direction_live raw (b,false)).mp (Nat.le_trans both (Nat.min_le_left _ _))
    rw [←dst,←src]
    exact other

/-- The neighbor, role and reverse-connector checks in the directed Python scan. -/
structure LocalChecks {m : Nat} (raw : Edges m) : Prop where
  detours : ∀ v, used (pairs raw) v = false →
    ∃ i j, i ≠ j ∧ incoming raw v = [exit raw i] ∧ outgoing raw v = [entry raw j]
  direct : ∀ i v, used (pairs raw) v = true → v ∈ outgoing raw (exit raw i) →
    ∃ j, i ≠ j ∧ v = entry raw j
  reciprocal : ∀ i j, i ≠ j → connector raw i j = true → connector raw j i = true

theorem local_checks {m : Nat} (raw : Edges m) (k : Nat) {live : 0 < raw.length}
    (valid : DeletionPortRecognition.conditions raw k live) : LocalChecks raw :=
  ⟨unused_path raw valid.2.2.2.1,direct_to_entry raw valid.2.2.2.1,
    widths_reciprocal raw k valid.2.2.2.2⟩

end NPFormal.DeletionPortScanConditions
