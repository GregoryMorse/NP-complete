import DeletionPortWholeScanCheck
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionPortEvents
open TightCoverBudget (Edges)
open DeletionPortParser (pairs layout used incoming outgoing proposedFan)
open DeletionPortScanConditions (entry exit PortShape unique_ports used_iff scannedDetours)
open DeletionPortWholeScan (directArcs direct_member scanArcs)

def indexOfRole {m n : Nat} (name : Fin n → Fin m) (v : Fin m) : Option (Fin n) :=
  (List.finRange n).find? fun i => decide (name i = v)

theorem index_iff {m n : Nat} {name : Fin n → Fin m} (injective : Function.Injective name)
    (v : Fin m) (i : Fin n) : indexOfRole name v = some i ↔ name i = v := by
  have hit {j : Fin n} (found : indexOfRole name v = some j) : name j = v := by
    unfold indexOfRole at found
    have test := List.find?_some found
    exact of_decide_eq_true test
  constructor
  · exact hit
  · intro valid
    cases found : indexOfRole name v with
    | none =>
      exfalso
      exact List.find?_eq_none.mp found i (List.mem_finRange i) (by simp [valid])
    | some j =>
      exact congrArg some (injective ((hit found).trans valid.symm))

abbrev Key {m : Nat} (raw : Edges m) := Fin (pairs raw).length × Fin (pairs raw).length

def namedKey {m : Nat} (raw : Edges m) (a b : Fin m) : Option (Key raw) :=
  (indexOfRole (exit raw) a).bind fun i =>
    (indexOfRole (entry raw) b).map fun j => (i,j)

theorem key_iff {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (a b : Fin m) (i j : Fin (pairs raw).length) :
    namedKey raw a b = some (i,j) ↔ exit raw i = a ∧ entry raw j = b := by
  have names := unique_ports raw valid
  rw [← index_iff names.2.1, ← index_iff names.1]
  cases left : indexOfRole (exit raw) a <;> cases right : indexOfRole (entry raw) b <;>
    simp [namedKey,left,right]

def detourEvent {m : Nat} (raw : Edges m) (v : Fin m) : Option (Key raw) :=
  if used (pairs raw) v then none else
    match incoming raw v,outgoing raw v with
    | [a],[b] => namedKey raw a b
    | _,_ => none

theorem detour_event_iff {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (v : Fin m) (i j : Fin (pairs raw).length) :
    detourEvent raw v = some (i,j) ↔
      used (pairs raw) v = false ∧ incoming raw v = [exit raw i] ∧ outgoing raw v = [entry raw j] := by
  cases occupied : used (pairs raw) v
  · cases ins : incoming raw v with
    | nil => simp [detourEvent,occupied,ins]
    | cons a rest =>
      cases rest with
      | cons c tail => simp [detourEvent,occupied,ins]
      | nil =>
        cases outs : outgoing raw v with
        | nil => simp [detourEvent,occupied,ins,outs]
        | cons b rest =>
          cases rest with
          | cons c tail => simp [detourEvent,occupied,ins,outs]
          | nil => simp [detourEvent,occupied,ins,outs,key_iff raw valid,eq_comm]
  · simp [detourEvent,occupied]

def detourEvents {m : Nat} (raw : Edges m) : List (Key raw) :=
  (List.finRange m).filterMap (detourEvent raw)

def directEvents {m : Nat} (raw : Edges m) : List (Key raw) :=
  (directArcs raw).filterMap (fun (a,b) => namedKey raw a b)

def events {m : Nat} (raw : Edges m) : List (Key raw) := detourEvents raw ++ directEvents raw

def observedWidth {m : Nat} (raw : Edges m) : Fin (pairs raw).length → Fin (pairs raw).length → Nat :=
  let tape := events raw
  fun i j => tape.count (i,j)

private theorem compares (a b : Bool) (same : a = true ↔ b = true) : a = b := by
  cases a <;> cases b <;> simp_all

private theorem not_used (b : Bool) : (!b) = true ↔ b = false := by cases b <;> simp

private theorem count_filterMap {A B : Type} [DecidableEq B] [BEq B] [LawfulBEq B]
    (xs : List A) (f : A → Option B) (key : B) :
    (xs.filterMap f).count key = (xs.filter (fun v => decide (f v = some key))).length := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    cases observation : f a with
    | none => simp [List.filterMap_cons,observation,ih]
    | some b =>
      by_cases same : b = key
      · subst b
        simp [List.filterMap_cons,observation,ih]
      · simp [List.filterMap_cons,observation,same,ih]

theorem detour_count {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (i j : Fin (pairs raw).length) : (detourEvents raw).count (i,j) = (scannedDetours raw i j).length := by
  rw [detourEvents,count_filterMap]
  unfold scannedDetours
  apply congrArg List.length
  apply congrArg (fun test => (List.finRange m).filter test)
  funext v
  apply compares
  simp only [decide_eq_true_eq,Bool.and_eq_true,not_used]
  exact detour_event_iff raw valid v i j

private theorem has_direct {m : Nat} (raw : Edges m) (i j : Fin (pairs raw).length) :
    (exit raw i,entry raw j) ∈ directArcs raw ↔ (exit raw i,entry raw j) ∈ raw := by
  rw [direct_member]
  constructor
  · rintro ⟨index,source,out,_⟩
    have arc := (DeletionPortSeeds.outgoing_mem _ _ _).mp out
    exact source.symm ▸ arc
  · intro arc
    have usedTarget := (used_iff raw (entry raw j)).mpr ⟨j,Or.inl rfl⟩
    exact ⟨i,rfl,(DeletionPortSeeds.outgoing_mem _ _ _).mpr arc,usedTarget⟩

theorem direct_count {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (i j : Fin (pairs raw).length) :
    (directEvents raw).count (i,j) = (decide ((exit raw i,entry raw j) ∈ raw)).toNat := by
  have tape := (DeletionPortWholeScan.scan_arcs raw valid simple).nodup_iff.mpr simple
  have distinct : (directArcs raw).Nodup := (List.nodup_append.mp tape).2.1
  let select := fun e : Fin m × Fin m => decide (namedKey raw e.1 e.2 = some (i,j))
  let marks := fun e : Fin m × Fin m => e == (exit raw i,entry raw j)
  have same : select = marks := by
    funext e
    apply compares
    simp only [select,marks,decide_eq_true_eq,beq_iff_eq,key_iff raw valid]
    exact ⟨fun h => Prod.ext h.1.symm h.2.symm,
      fun h => ⟨(congrArg Prod.fst h).symm,(congrArg Prod.snd h).symm⟩⟩
  rw [directEvents,count_filterMap]
  change ((directArcs raw).filter select).length = _
  rw [same,← List.count_eq_length_filter,distinct.count]
  by_cases arrow : (exit raw i,entry raw j) ∈ raw
  · have included := (has_direct raw i j).mpr arrow
    simp [arrow,included]
  · have excluded : ¬ (exit raw i,entry raw j) ∈ directArcs raw := fun h => arrow ((has_direct raw i j).mp h)
    simp [arrow,excluded]

theorem observed_count {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (i j : Fin (pairs raw).length) : observedWidth raw i j =
      (decide ((exit raw i,entry raw j) ∈ raw)).toNat + (scannedDetours raw i j).length := by
  change ((detourEvents raw) ++ (directEvents raw)).count (i,j) = _
  rw [List.count_append,detour_count raw valid,direct_count raw valid simple, Nat.add_comm]

theorem width_agrees {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (d : DeletionPorts.Direction (proposedFan raw)) :
    observedWidth raw (DeletionPorts.origin _ d) (DeletionPorts.destination _ d) = DeletionAsymmetricPorts.width (layout raw) d :=
  (observed_count raw valid simple _ _).trans (DeletionPortScanConditions.width_count raw valid d).symm

theorem observed_positive {m : Nat} (raw : Edges m) {live : 0 < raw.length} (valid : PortShape raw live)
    (simple : raw.Nodup) (i j : Fin (pairs raw).length) :
    0 < observedWidth raw i j ↔ DeletionPortParser.connector raw i j = true := by
  rw [observed_count raw valid simple, ← DeletionPortScanConditions.detour_tape raw valid i j]
  change (0 < (DeletionPortParser.direct raw i j).toNat + (DeletionPortParser.detoursAt raw i j).length) ↔ _
  cases arrow : DeletionPortParser.direct raw i j <;> cases paths : DeletionPortParser.detoursAt raw i j <;>
    simp [DeletionPortParser.connector,arrow,paths] <;> omega

end NPFormal.DeletionPortEvents
