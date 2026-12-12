import DeletionPortNormalization
import DeletionDiscoveredViews
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionNormalizedPortCNF
open DeletionFan (Fan)
open DeletionAsymmetricPorts (Layout costs)
open DeletionPortEmission (cachedCheapest vertexRank)
open DeletionPortNormalization (normalized arcName)
open DeletionCycleAttach (Source)
open DeletionFallbackCNF (Clean target)
open DeletionFallbackSelector (BudgetRequest GraphRequest)
open DeletionSignedCNF (CoverView Selection SignedSource)

theorem clean {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) : Clean .directedArc (normalized l) :=
  ⟨DeletionPortNormalization.loopless l,DeletionPortNormalization.simple l unique ordered,fun eq => by cases eq⟩

def rawWords {m : Nat} (raw : TightCoverBudget.Edges m) (valid : Clean .directedArc raw) (k : Nat) :
    WitnessEquiv (Source .directedArc raw k) (DeletionPortRaw.RawWords raw k) :=
  (WitnessEquiv.refl _).restrict _ _ (fun w => and_comm.trans
    (and_congr (DeletionSignedCoverInputs.arc_hits raw valid w) Iff.rfl))

/-- Use the producer's shape certificate and the checked budget guard as a cover view. -/
def view {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) (k : Nat) (guard : DeletionCoverGuard.Guard (costs l) k) :
    CoverView (Source .directedArc (normalized l) k) (normalized l).length k := by
  let shape := DeletionPortNormalization.shape l unique ordered
  have injective : Function.Injective (fun i => arcName l (.internal i)) := by
    intro a b eq
    exact DeletionAsymmetricPorts.Arc.internal.inj ((DeletionPortRaw.arcEquiv shape).encode_injective eq)
  exact ⟨n,p.edges,fun i => arcName l (.internal i),injective,
    (rawWords (normalized l) (clean l unique ordered) k).trans (DeletionPortRaw.witnesses shape k guard),
    some (DeletionDiscoveredViews.cliqueView p.edges)⟩

theorem min_guard {n : Nat} (p : Fan n) (k : Nat) (nonempty : p.edges ≠ []) :
    DeletionBitmapCoverGuard.check (costs (cachedCheapest p k)) k = true := by
  rw [DeletionPortEmission.cached_cheapest]
  exact DeletionGuardedPortMinimum.cheapest_passes p k nonempty

theorem emitted_size {n : Nat} (p : Fan n) (k : Nat) :
    ((DeletionPortRaw.vertices (cachedCheapest p k)).length,(normalized (cachedCheapest p k)).length) =
        DeletionGuardedPortMinimum.sizes (DeletionGuardedPortMinimum.cheapest p k) := by
  have arcCount : (normalized (cachedCheapest p k)).length = (DeletionPortEmission.minimizer p k).length :=
    (DeletionPortNormalization.permutation (cachedCheapest p k)).length_eq
  rw [arcCount]
  exact DeletionPortEmission.minimizer_sizes p k

def compile {n : Nat} (p : Fan n) (unique : p.edges.Nodup) (ordered : ∀ e ∈ p.edges, e.1 < e.2)
    (k : Int) (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    Selection (SignedSource .directedArc (normalized (cachedCheapest p k.toNat)) k) narrow :=
  let l := cachedCheapest p k.toNat
  DeletionSignedCNF.compile .directedArc (normalized l) (clean l unique ordered) k
    (fun _ => if nonempty : p.edges ≠ [] then
      some (view l unique ordered k.toNat
        (DeletionBitmapCoverGuard.certifies (costs l) k.toNat nonempty (min_guard p k.toNat nonempty)))
      else none) budget graph narrow

def tightWitnesses {n : Nat} (p : Fan n) (unique : p.edges.Nodup) (ordered : ∀ e ∈ p.edges, e.1 < e.2)
    (nonempty : p.edges ≠ []) (budget : BudgetRequest) (graph : GraphRequest) (narrow : Bool) :
    let k := DeletionCoverWidthMinimum.lower p.edges
    WitnessEquiv {w // TightCoverBudget.covers p.edges w ∧ TightCoverBudget.selectedCount w = k}
      (Solutions (target narrow) (compile p unique ordered (Int.ofNat k) budget graph narrow).candidate.output) := by
  let k := DeletionCoverWidthMinimum.lower p.edges
  let l := cachedCheapest p k
  let raw := normalized l
  let tight := DeletionGuardedPortMinimum.tight_witnesses
    (DeletionPortNormalization.shape l unique ordered) nonempty (min_guard p k nonempty)
  let ordinary := (DeletionSignedCNF.naturalize .directedArc raw (Int.ofNat k)
    (Int.ofNat_le.mpr (Nat.zero_le k))).trans
    (rawWords raw (clean l unique ordered) k)
  exact (tight.symm.trans ordinary.symm).trans
    (compile p unique ordered (Int.ofNat k) budget graph narrow).candidate.witnesses

end NPFormal.DeletionNormalizedPortCNF
