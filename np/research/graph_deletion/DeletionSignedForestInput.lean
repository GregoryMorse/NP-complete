import DeletionSignedCoverInputs
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionSignedForestInput
open DeletionCycleGraph (Edges)
open DeletionCycleCNF (HitsCycles)
open DeletionCycleMasks (hit_iff)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean)
open DeletionSignedCNF (CliqueView CoverView)
open DeletionBidirectedView (Walk)
open DeletionForestValidity (Forest Live)
open TightCoverBudget (covers selectedCount)

theorem forest_hits_odd {m : Nat} (raw : Edges m) (w : Fin m → Bool)
    (forest : HitsCycles .forest raw w) : HitsCycles .odd raw w := by
  have rejects := (hit_iff .forest raw w).mp forest
  apply (hit_iff .odd raw w).mpr
  rintro ⟨p,h,valid,closing,back,length⟩
  exact rejects ⟨p,h,valid,closing,back,⟨length.1,fun impossible => by cases impossible⟩⟩

theorem walk_first {V : Type} {edge : V → V → Prop} {a b : V}
    (path : Walk edge (fun _ => false) a b) : ∃ c,edge a c := by
  induction path with
  | step step _ _ => exact ⟨_,step⟩
  | append _ _ first _ => exact first

theorem walk_last {V : Type} {edge : V → V → Prop} {a b : V}
    (path : Walk edge (fun _ => false) a b) : ∃ c,edge c b := by
  induction path with
  | step step _ _ => exact ⟨_,step⟩
  | append _ _ _ last => exact last

def UniqueNeighbor {V : Type} (edge : V → V → Prop) (a b : V) : Prop :=
  ∀ c,edge a c → c=b

theorem forest_of_degree_one {V : Type} {edge : V → V → Prop}
    (loopless : ∀ a,¬edge a a) (symmetric : ∀ a b,edge a b → edge b a)
    (leaf : ∀ a b,edge a b → UniqueNeighbor edge a b ∨ UniqueNeighbor edge b a) :
    Forest edge := by
  intro a b edgeAB connected
  rcases connected with same | path
  · subst b
    exact loopless a edgeAB
  · rcases leaf a b edgeAB with first | last
    · obtain ⟨c,step⟩ := walk_first path
      exact step.2 (Or.inl ⟨rfl,first c step.1⟩)
    · obtain ⟨c,step⟩ := walk_last path
      exact step.2 (Or.inl ⟨last c (symmetric c b step.1),rfl⟩)

def retained {n : Nat} (p : DeletionFan.Fan n) (w : DeletionFan.Vertex p → Bool)
    (a b : DeletionFan.Vertex p) : Prop :=
  DeletionFan.adjacent p a b ∧ w a=false ∧ w b=false

theorem fan_leaf {n : Nat} (p : DeletionFan.Fan n) (w : DeletionFan.Vertex p → Bool)
    (cover : covers p.edges (DeletionFan.coreMask w)) (a b : DeletionFan.Vertex p)
    (edge : retained p w a b) :
    UniqueNeighbor (retained p w) a b ∨ UniqueNeighbor (retained p w) b a := by
  cases a with
  | inl a =>
    cases b with
    | inl b => exact False.elim (DeletionFan.no_retained_core_edge p w cover a b edge.2.1 edge.2.2 edge.1)
    | inr b =>
      exact Or.inr (fun c joined => DeletionFan.satellite_degree p w cover b c (.inl a)
        joined.2.2 edge.2.1 joined.1 (DeletionFan.symmetric p _ _ edge.1))
  | inr a =>
    exact Or.inl (fun c joined => DeletionFan.satellite_degree p w cover a c b
      joined.2.2 edge.2.2 joined.1 edge.1)

theorem retained_forest {n m : Nat} {p : DeletionFan.Fan n} {raw : Edges m}
    {label : DeletionFan.Vertex p → Fin m} (shape : DeletionFanRaw.Shape p raw label)
    (loopless : ∀ a : Fin m,(a,a)∉raw) (w : Fin m → Bool)
    (cover : covers p.edges (fun v => w (label (.inl v)))) : Forest (Live raw w) := by
  let names := DeletionFanRaw.vertexLabels shape
  have toFan (a b : Fin m) (joined : Live raw w a b) :
      retained p (w ∘ label) (names.decode a) (names.decode b) := by
    have transport :
        retained p (w ∘ label) (names.decode a) (names.decode b) ↔
          Live raw w (names.encode (names.decode a)) (names.encode (names.decode b)) :=
      and_congr (DeletionFanRaw.edges_from_shape shape _ _) Iff.rfl
    exact transport.mpr (by simpa only [names.encode_decode] using joined)
  have pull (a b : Fin m)
      (unique : UniqueNeighbor (retained p (w ∘ label)) (names.decode a) (names.decode b)) :
      UniqueNeighbor (Live raw w) a b := by
    intro c joined
    have same := congrArg names.encode (unique _ (toFan a c joined))
    simpa only [names.encode_decode] using same
  apply forest_of_degree_one
  · exact fun a h => loopless a (h.1.elim id id)
  · exact fun _ _ h => ⟨h.1.symm,h.2.2,h.2.1⟩
  · intro a b joined
    rcases fan_leaf p (w ∘ label) cover _ _ (toFan a b joined) with first | last
    · exact Or.inl (pull a b first)
    · exact Or.inr (pull b a last)

theorem guarded_forest {m q : Nat} (raw : Edges m) (shape : Clean .forest raw) (k : Nat)
    (owner : Option (Fin (DeletionFanParser.coreLabels raw).length → Fin q))
    (accepted : DeletionFanParser.checked raw k owner=true) (w : Fin m → Bool) :
    (HitsCycles .forest raw w ∧ selectedCount w≤k) ↔
      (covers (DeletionFanParser.base raw) (fun v => w ((DeletionFanParser.coreLabels raw).get v))
        ∧ selectedCount w≤k) := by
  let cert := DeletionFanParser.certificates raw k owner accepted
  constructor
  · rintro ⟨forest,budget⟩
    have odd := forest_hits_odd raw w forest
    have rawOdd := (DeletionParityCycleBridge.odd raw shape.loopless w).mp odd
    exact (DeletionFanRaw.checked_cover_view cert.1 .oddCycle k cert.2 w).mp ⟨rawOdd,budget⟩
  · rintro ⟨cover,budget⟩
    exact ⟨(DeletionForestCycleBridge.forest raw shape.loopless w).mpr
      (retained_forest cert.1 shape.loopless w cover),budget⟩

def forestFan {m q : Nat} (raw : Edges m) (shape : Clean .forest raw) (k : Nat)
    (owner : Option (Fin (DeletionFanParser.coreLabels raw).length → Fin q))
    (accepted : DeletionFanParser.checked raw k owner=true)
    (partition : Option (CliqueView (DeletionFanParser.base raw))) :
    CoverView (Source .forest raw k) m k := by
  let cert := DeletionFanParser.certificates raw k owner accepted
  have injective : Function.Injective (DeletionFanParser.coreLabels raw).get := by
    intro a b same
    have labeled : (Sum.inl a : DeletionFan.Vertex _) = Sum.inl b :=
      DeletionFanRaw.labels_injective cert.1 same
    exact Sum.inl.inj labeled
  exact ⟨_,DeletionFanParser.base raw,(DeletionFanParser.coreLabels raw).get,injective,
    (WitnessEquiv.refl _).restrict _ _ (fun w => and_comm.trans (guarded_forest raw shape k owner accepted w)),
    partition⟩

end NPFormal.DeletionSignedForestInput
