import NPFormal.Hamiltonian.PathCycleSemantics
import NPFormal.FiniteModels
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.PathCycleSemantics

theorem source_positive (g : HamiltonianEncoding.Instance) (large : minimumOrder g.directed≤g.n+1) :
    0<g.n := by
  unfold minimumOrder at large
  split at large <;> omega

def admitted (g : HamiltonianEncoding.Instance) (positive : 0<g.n)
    (outgoing incoming : Fin g.n → Bool) (w : Solutions problem g) : Bool :=
  outgoing (w.val.val (head g.n positive)) && incoming (w.val.val (tail g.n positive))

theorem admitted_iff (g : HamiltonianEncoding.Instance) (positive : 0<g.n)
    (outgoing incoming : Fin g.n → Bool) (w : Solutions problem g) :
    admitted g positive outgoing incoming w=true ↔ rootOK positive outgoing incoming w.val := by
  simp [admitted,rootOK,Bool.and_eq_true]

def admittedWitnesses (g : HamiltonianEncoding.Instance)
    (outgoing incoming : Fin g.n → Bool) (large : minimumOrder g.directed≤g.n+1) :
    WitnessEquiv {w : Solutions problem g // admitted g (source_positive g large) outgoing incoming w=true}
      (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming)) :=
  ((WitnessEquiv.refl _).restrict _ _ (admitted_iff g (source_positive g large) outgoing incoming)).trans
    (withAttachmentsWitnesses g outgoing incoming large)

theorem admitted_count (g : HamiltonianEncoding.Instance) (outgoing incoming : Fin g.n → Bool)
    (large : minimumOrder g.directed≤g.n+1)
    [BEq (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))]
    [LawfulBEq (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))]
    (source : Enumeration (Solutions problem g))
    (target : Enumeration (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))) :
    target.values.length=(source.values.filter (admitted g (source_positive g large) outgoing incoming)).length := by
  let filter := admitted g (source_positive g large) outgoing incoming
  have h := witness_count_eq (admittedWitnesses g outgoing incoming large)
    (FiniteModels.filterEnumeration source filter) target
  rw [← h,FiniteModels.filterEnumeration_length]

theorem strict_factor_excluded (g : HamiltonianEncoding.Instance) (outgoing incoming : Fin g.n → Bool)
    (large : minimumOrder g.directed≤g.n+1)
    [BEq (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))]
    [LawfulBEq (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))]
    (source : Enumeration (Solutions problem g))
    (target : Enumeration (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming)))
    (positive : 0<source.values.length) (q : Nat) (hq : 0<q)
    (factor : target.values.length=source.values.length*q) : q=1 := by
  have bound := List.length_filter_le (admitted g (source_positive g large) outgoing incoming) source.values
  rw [← admitted_count g outgoing incoming large source target,factor] at bound
  by_cases one : q=1
  · exact one
  · have twice := Nat.mul_le_mul_left source.values.length (by omega : 2≤q)
    omega

theorem outgoing_forced (g : HamiltonianEncoding.Instance) (outgoing incoming : Fin g.n → Bool)
    (large : minimumOrder g.directed≤g.n+1) (v : Fin g.n)
    (first : ∀ w : Solutions problem g,w.val.val (head g.n (source_positive g large))=v)
    (target : Nonempty (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))) :
    outgoing v=true := by
  obtain ⟨w⟩ := target
  let p := (withAttachmentsWitnesses g outgoing incoming large).decode w
  simpa only [first p.val] using p.property.1

theorem incoming_forced (g : HamiltonianEncoding.Instance) (outgoing incoming : Fin g.n → Bool)
    (large : minimumOrder g.directed≤g.n+1) (v : Fin g.n)
    (last : ∀ w : Solutions problem g,w.val.val (tail g.n (source_positive g large))=v)
    (target : Nonempty (Solutions HamiltonianEncoding.problem (withAttachments g outgoing incoming))) :
    incoming v=true := by
  obtain ⟨w⟩ := target
  let p := (withAttachmentsWitnesses g outgoing incoming large).decode w
  simpa only [last p.val] using p.property.2

theorem neighbor_forced (g : HamiltonianEncoding.Instance) (neighbors : Fin g.n → Bool)
    (large : minimumOrder g.directed≤g.n+1) (v : Fin g.n)
    (endVertex : ∀ w : Solutions problem g,w.val.val (head g.n (source_positive g large))=v ∨
      w.val.val (tail g.n (source_positive g large))=v)
    (target : Nonempty (Solutions HamiltonianEncoding.problem (withAttachments g neighbors neighbors))) :
    neighbors v=true := by
  obtain ⟨w⟩ := target
  let p := (withAttachmentsWitnesses g neighbors neighbors large).decode w
  rcases endVertex p.val with first|last
  · simpa only [first] using p.property.1
  · simpa only [last] using p.property.2

end NPFormal.PathCycleSemantics
