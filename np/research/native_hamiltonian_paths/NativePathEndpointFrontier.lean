import Init.Data.List.Perm
import NPFormal.Hamiltonian.PathCycleMasks
import NPFormal.Hamiltonian.PathCycleCosts

set_option autoImplicit false

namespace NPFormal.NativePathEndpointFrontier

open PathCycleSemantics

variable (g : HamiltonianEncoding.Instance)
variable (live : minimumOrder g.directed ≤ g.n+1)

private def first (w : Solutions problem g) : Fin g.n :=
  w.val.val (head g.n (source_positive g live))

private def last (w : Solutions problem g) : Fin g.n :=
  w.val.val (tail g.n (source_positive g live))

def support {A : Type} {n : Nat} (source : Enumeration A)
    (endpoint : A → Fin n) (v : Fin n) : Bool :=
  source.values.any (fun w => endpoint w == v)

theorem support_iff {A : Type} {n : Nat} (source : Enumeration A)
    (endpoint : A → Fin n) (v : Fin n) :
    support source endpoint v = true ↔ ∃ w, endpoint w = v := by
  constructor
  · intro found
    obtain ⟨w,_,equal⟩ := List.any_eq_true.mp found
    exact ⟨w,eq_of_beq equal⟩
  · rintro ⟨w,equal⟩
    exact List.any_eq_true.mpr ⟨w,source.complete w,by rw [equal]; exact BEq.rfl⟩

private theorem maskSize_le {n : Nat} {small big : Fin n → Bool}
    (contains : ∀ v, small v = true → big v = true) : maskSize small ≤ maskSize big := by
  have noDup := (List.nodup_finRange n).filter small
  exact List.Nodup.length_le_of_subset noDup (by
    intro v member
    obtain ⟨present,keep⟩ := List.mem_filter.mp member
    exact List.mem_filter.mpr ⟨present,contains v keep⟩)

/-- Equal counts force every source witness to survive in the one-root format. -/
theorem equal_count_iff_admits_all (outgoing incoming : Fin g.n → Bool)
    [BEq (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))]
    [LawfulBEq (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))]
    (source : Enumeration (Solutions problem g))
    (target : Enumeration (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))) :
    target.values.length = source.values.length ↔
      ∀ w : Solutions problem g, rootOK (source_positive g live) outgoing incoming w.val := by
  rw [admitted_count g outgoing incoming live source target]
  constructor
  · intro exactCount w
    have filtered : List.Sublist
        (source.values.filter (admitted g (source_positive g live) outgoing incoming))
        source.values := List.filter_sublist
    have same := filtered.eq_of_length exactCount
    exact (admitted_iff g (source_positive g live) outgoing incoming w).mp
      (List.filter_eq_self.mp same w (source.complete w))
  · intro all
    rw [List.filter_eq_self.mpr (fun w _ =>
      (admitted_iff g (source_positive g live) outgoing incoming w).mpr (all w))]

def startMask (source : Enumeration (Solutions problem g)) : Fin g.n → Bool :=
  support source (first g live)

def endMask (source : Enumeration (Solutions problem g)) : Fin g.n → Bool :=
  support source (last g live)

def endpointMask (source : Enumeration (Solutions problem g)) (v : Fin g.n) : Bool :=
  startMask g live source v || endMask g live source v

private def allWitnesses (outgoing incoming : Fin g.n → Bool)
    (keeps : ∀ w : Solutions problem g, rootOK (source_positive g live) outgoing incoming w.val) :
    WitnessEquiv (Solutions problem g)
      (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming)) :=
  (show WitnessEquiv (Solutions problem g)
    {w : Solutions problem g // rootOK (source_positive g live) outgoing incoming w.val} from
    ⟨fun w => ⟨w,keeps w⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩).trans
      (withAttachmentsWitnesses g outgoing incoming live)

def directedWitnesses (source : Enumeration (Solutions problem g)) :
    WitnessEquiv (Solutions problem g)
      (Solutions HamiltonianEncoding.problem
        (withAttachments g (startMask g live source) (endMask g live source))) :=
  allWitnesses g live _ _ (fun w =>
    ⟨(support_iff source _ _).mpr ⟨w,rfl⟩,(support_iff source _ _).mpr ⟨w,rfl⟩⟩)

def undirectedWitnesses (source : Enumeration (Solutions problem g)) :
    WitnessEquiv (Solutions problem g)
      (Solutions HamiltonianEncoding.problem
        (withAttachments g (endpointMask g live source) (endpointMask g live source))) :=
  allWitnesses g live _ _ (fun w =>
    ⟨Bool.or_eq_true_iff.mpr (Or.inl ((support_iff source _ _).mpr ⟨w,rfl⟩)),
      Bool.or_eq_true_iff.mpr (Or.inr ((support_iff source _ _).mpr ⟨w,rfl⟩))⟩)

/-- Separate start/end support attains the arc minimum in the fixed-graph,
one-root class. The witness enumeration is an assumption of this statement. -/
theorem directed_minimum (outgoing incoming : Fin g.n → Bool)
    [BEq (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))]
    [LawfulBEq (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))]
    (source : Enumeration (Solutions problem g))
    (target : Enumeration (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming)))
    (exactCount : target.values.length = source.values.length) :
    (HamiltonianBounds.arcs
      (withAttachments g (startMask g live source) (endMask g live source)).adjacent).length ≤
    (HamiltonianBounds.arcs (withAttachments g outgoing incoming).adjacent).length := by
  have keeps := (equal_count_iff_admits_all g live outgoing incoming source target).mp exactCount
  have left : maskSize (startMask g live source) ≤ maskSize outgoing := by
    apply maskSize_le
    intro v present
    obtain ⟨w,equal⟩ := (support_iff source (first g live) v).mp present
    exact equal ▸ (keeps w).1
  have right : maskSize (endMask g live source) ≤ maskSize incoming := by
    apply maskSize_le
    intro v present
    obtain ⟨w,equal⟩ := (support_iff source (last g live) v).mp present
    exact equal ▸ (keeps w).2
  simp only [withAttachments,masked_arcs]
  omega

/-- With symmetric root edges, the union of the two supports attains the
edge minimum in the same fixed-graph class. -/
theorem undirected_minimum (symmetric : ∀ u v, g.adjacent u v = g.adjacent v u)
    (neighbors : Fin g.n → Bool)
    [BEq (Solutions HamiltonianEncoding.problem (withAttachments g neighbors neighbors))]
    [LawfulBEq (Solutions HamiltonianEncoding.problem (withAttachments g neighbors neighbors))]
    (source : Enumeration (Solutions problem g))
    (target : Enumeration (Solutions HamiltonianEncoding.problem (withAttachments g neighbors neighbors)))
    (exactCount : target.values.length = source.values.length) :
    (FiniteGraphCounts.edges
      (withAttachments g (endpointMask g live source) (endpointMask g live source)).adjacent).length ≤
    (FiniteGraphCounts.edges (withAttachments g neighbors neighbors).adjacent).length := by
  have keeps := (equal_count_iff_admits_all g live neighbors neighbors source target).mp exactCount
  have bound : maskSize (endpointMask g live source) ≤ maskSize neighbors := by
    apply maskSize_le
    intro v present
    rcases Bool.or_eq_true_iff.mp present with left|right
    · obtain ⟨w,equal⟩ := (support_iff source (first g live) v).mp left
      exact equal ▸ (keeps w).1
    · obtain ⟨w,equal⟩ := (support_iff source (last g live) v).mp right
      exact equal ▸ (keeps w).2
  simp only [withAttachments,masked_edges _ symmetric]
  omega

end NPFormal.NativePathEndpointFrontier
