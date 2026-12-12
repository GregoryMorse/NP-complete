import DeletionFanRaw
import DeletionPortRaw
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionProductionViews
open TightCoverBudget

def fanCheck {n m q : Nat} (p : DeletionFan.Fan n) (raw : Edges m)
    (labels : DeletionFan.Vertex p → Fin m) (budget : Nat) (owner : Option (Fin n → Fin q)) : Bool :=
  DeletionFanRaw.checkShape p raw labels && DeletionCoverGuard.check p budget owner

theorem fanCertificates {n m q : Nat} (p : DeletionFan.Fan n) (raw : Edges m)
    (labels : DeletionFan.Vertex p → Fin m) (budget : Nat) (owner : Option (Fin n → Fin q))
    (ok : fanCheck p raw labels budget owner=true) :
    DeletionFanRaw.Shape p raw labels ∧ DeletionCoverGuard.Guard p budget := by
  obtain ⟨shape,guard⟩ := (Bool.and_eq_true _ _).mp ok
  exact ⟨(DeletionFanRaw.check_shape_iff _ _ _).mp shape,
    DeletionCoverGuard.check_sound _ _ _ guard⟩

theorem fanAccepts {n m q : Nat} (p : DeletionFan.Fan n) (raw : Edges m)
    (labels : DeletionFan.Vertex p → Fin m) (budget : Nat) (owner : Option (Fin n → Fin q))
    (ok : fanCheck p raw labels budget owner=true) (mode : DeletionFan.Mode) (w : Fin m → Bool) :
    (DeletionFanRaw.rawOK raw mode w ∧ selectedCount w≤budget) ↔
      (covers p.edges (fun v => w (labels (.inl v))) ∧ selectedCount w≤budget) :=
  let cert := fanCertificates p raw labels budget owner ok
  DeletionFanRaw.checked_cover_view cert.1 mode budget cert.2 w

def portCheck {n m q : Nat} {p : DeletionFan.Fan n} (l : DeletionAsymmetricPorts.Layout p)
    (raw : Edges m) (vertices : DeletionAsymmetricPorts.Vertex l → Fin m)
    (arcs : DeletionAsymmetricPorts.Arc l → Fin raw.length) (budget : Nat)
    (owner : Option (Fin n → Fin q)) : Bool :=
  DeletionPortRaw.checkShape l raw vertices arcs &&
    DeletionCoverGuard.check (DeletionAsymmetricPorts.costs l) budget owner

theorem portCertificates {n m q : Nat} {p : DeletionFan.Fan n} (l : DeletionAsymmetricPorts.Layout p)
    (raw : Edges m) (vertices : DeletionAsymmetricPorts.Vertex l → Fin m)
    (arcs : DeletionAsymmetricPorts.Arc l → Fin raw.length) (budget : Nat)
    (owner : Option (Fin n → Fin q)) (ok : portCheck l raw vertices arcs budget owner=true) :
    DeletionPortRaw.Shape l raw vertices arcs ∧
      DeletionCoverGuard.Guard (DeletionAsymmetricPorts.costs l) budget := by
  obtain ⟨shape,guard⟩ := (Bool.and_eq_true _ _).mp ok
  exact ⟨DeletionPortRaw.checked_shape _ _ _ _ shape,
    DeletionCoverGuard.check_sound _ _ _ guard⟩

def portWitnesses {n m q : Nat} {p : DeletionFan.Fan n} (l : DeletionAsymmetricPorts.Layout p)
    (raw : Edges m) (vertices : DeletionAsymmetricPorts.Vertex l → Fin m)
    (arcs : DeletionAsymmetricPorts.Arc l → Fin raw.length) (budget : Nat)
    (owner : Option (Fin n → Fin q)) (ok : portCheck l raw vertices arcs budget owner=true) :
    WitnessEquiv (DeletionPortRaw.RawWords raw budget)
      {w // covers p.edges (fun v => w (arcs (.internal v))) ∧ selectedCount w≤budget} :=
  let cert := portCertificates l raw vertices arcs budget owner ok
  DeletionPortRaw.witnesses cert.1 budget cert.2

end NPFormal.DeletionProductionViews
