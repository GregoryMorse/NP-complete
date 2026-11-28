import DeletionFanRaw
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanParser
open TightCoverBudget DeletionFan
open DeletionFanRaw (rawAdjacent checkShape)

def neighbors {m : Nat} (raw : Edges m) (v : Fin m) : List (Fin m) :=
  (List.finRange m).filter (fun u => decide (rawAdjacent raw v u))

/-- A leaf and its lone satellite can have the same two neighbors up to
    exchange of their labels. Choose the smaller available representative. -/
def coreVertex {m : Nat} (raw : Edges m) (v : Fin m) : Bool :=
  match neighbors raw v with
  | [a,b] =>
    (decide (v<a) && decide ((neighbors raw a).length=2) && decide (b∈neighbors raw a)) ||
    (decide (v<b) && decide ((neighbors raw b).length=2) && decide (a∈neighbors raw b))
  | _ => true

def coreLabels {m : Nat} (raw : Edges m) : List (Fin m) := (List.finRange m).filter (coreVertex raw)

def base {m : Nat} (raw : Edges m) : Edges (coreLabels raw).length :=
  let core := coreLabels raw
  let ids := List.finRange core.length
  (ids.flatMap (fun i => ids.map (fun j => (i,j)))).filter (fun (i,j) =>
    decide (i<j) && decide (rawAdjacent raw (core.get i) (core.get j)))

def group {m : Nat} (raw : Edges m) (e : Fin (coreLabels raw).length × Fin (coreLabels raw).length) :
    List (Fin m) :=
  let core := coreLabels raw
  (List.finRange m).filter (fun v => !coreVertex raw v && decide (neighbors raw v=[core.get e.1,core.get e.2]))

def proposedFan {m : Nat} (raw : Edges m) : Fan (coreLabels raw).length where
  edges := base raw
  width i := (group raw ((base raw).get i)).length
  loopless := by
    intro e member
    have ordered := (Bool.and_eq_true _ _).mp (List.mem_filter.mp member).2
    exact Nat.ne_of_lt (of_decide_eq_true ordered.1) ∘ congrArg Fin.val

def names {m : Nat} (raw : Edges m) : Vertex (proposedFan raw) → Fin m
  | .inl i => (coreLabels raw).get i
  | .inr s => (group raw ((base raw).get s.1)).get s.2

def checked {m q : Nat} (raw : Edges m) (budget : Nat)
    (owner : Option (Fin (coreLabels raw).length → Fin q)) : Bool :=
  decide (1≤budget) && decide ((base raw).length>0) &&
    ((coreLabels raw).all fun v => decide ((neighbors raw v).length≠1)) &&
    checkShape (proposedFan raw) raw (names raw) &&
    DeletionCoverGuard.check (proposedFan raw) budget owner

theorem certificates {m q : Nat} (raw : Edges m) (budget : Nat)
    (owner : Option (Fin (coreLabels raw).length → Fin q)) (ok : checked raw budget owner=true) :
    DeletionFanRaw.Shape (proposedFan raw) raw (names raw) ∧ DeletionCoverGuard.Guard (proposedFan raw) budget := by
  have h := (Bool.and_eq_true _ _).mp ok
  exact ⟨(DeletionFanRaw.check_shape_iff _ _ _).mp ((Bool.and_eq_true _ _).mp h.1).2,
    DeletionCoverGuard.check_sound _ budget owner h.2⟩

theorem accepted_iff {m q : Nat} (raw : Edges m) (budget : Nat)
    (owner : Option (Fin (coreLabels raw).length → Fin q)) (ok : checked raw budget owner=true)
    (mode : Mode) (w : Fin m → Bool) :
    (DeletionFanRaw.rawOK raw mode w ∧ selectedCount w≤budget) ↔
      (covers (base raw) (fun v => w ((coreLabels raw).get v)) ∧ selectedCount w≤budget) :=
  let proof := certificates raw budget owner ok
  DeletionFanRaw.checked_cover_view proof.1 mode budget proof.2 w

def witnesses {m q : Nat} (raw : Edges m) (budget : Nat)
    (owner : Option (Fin (coreLabels raw).length → Fin q)) (ok : checked raw budget owner=true) (mode : Mode) :
    WitnessEquiv (DeletionFanRaw.RawWords raw mode budget)
      {w // covers (base raw) (fun v => w ((coreLabels raw).get v)) ∧ selectedCount w≤budget} :=
  (WitnessEquiv.refl (Fin m → Bool)).restrict _ _ (accepted_iff raw budget owner ok mode)

end NPFormal.DeletionFanParser
