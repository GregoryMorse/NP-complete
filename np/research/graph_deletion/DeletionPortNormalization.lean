import DeletionPortEmission
import Init.Data.List.Sort.Lemmas
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionPortNormalization
open DeletionFan (Fan)
open DeletionAsymmetricPorts (Layout Arc)
open DeletionPortEmission (raw endpoints vertexRank)

/-- Python's tuple order on a pair of nonnegative vertex labels. -/
def lexLE {m : Nat} (a b : Fin m × Fin m) : Bool :=
  decide (a.1.val < b.1.val ∨ a.1.val = b.1.val ∧ a.2.val ≤ b.2.val)

private theorem lex_trans {m : Nat} (a b c : Fin m × Fin m)
    (ab : lexLE a b = true) (bc : lexLE b c = true) : lexLE a c = true := by
  simp only [lexLE, decide_eq_true_eq] at ab bc ⊢
  omega

private theorem lex_total {m : Nat} (a b : Fin m × Fin m) : (lexLE a b || lexLE b a) = true := by
  simp only [Bool.or_eq_true, lexLE, decide_eq_true_eq]
  omega

private theorem lex_antisymm {m : Nat} (a b : Fin m × Fin m)
    (ab : lexLE a b = true) (ba : lexLE b a = true) : a = b := by
  simp only [lexLE, decide_eq_true_eq] at ab ba
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

def normalized {n : Nat} {p : Fan n} (l : Layout p) :
    TightCoverBudget.Edges (DeletionPortRaw.vertices l).length :=
  (raw l).mergeSort lexLE

theorem permutation {n : Nat} {p : Fan n} (l : Layout p) : (normalized l).Perm (raw l) :=
  List.mergeSort_perm _ _

theorem sorted {n : Nat} {p : Fan n} (l : Layout p) : (normalized l).Pairwise (fun a b => lexLE a b = true) :=
  List.pairwise_mergeSort lex_trans lex_total _

theorem canonical {n : Nat} {p : Fan n} (l : Layout p) {other : TightCoverBudget.Edges (DeletionPortRaw.vertices l).length}
    (same : other.Perm (raw l)) (ordered : other.Pairwise (fun a b => lexLE a b = true)) :
    other = normalized l :=
  List.Perm.eq_of_pairwise (fun a b _ _ h g => lex_antisymm a b h g)
    ordered (sorted l) (same.trans (permutation l).symm)

theorem simple {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) : (normalized l).Nodup :=
  (permutation l).nodup_iff.mpr (DeletionPortEmission.raw_simple l unique ordered)

theorem loopless {n : Nat} {p : Fan n} (l : Layout p) (i : Fin (DeletionPortRaw.vertices l).length) :
    (i,i) ∉ normalized l := fun h => DeletionPortEmission.raw_loopless l i ((permutation l).mem_iff.mp h)

private theorem endpoint_member {n : Nat} {p : Fan n} (l : Layout p) (a : Arc l) :
    endpoints l a ∈ normalized l :=
  (permutation l).mem_iff.mpr (List.mem_map.mpr ⟨a,DeletionPortRaw.arc_member l a,rfl⟩)

def arcName {n : Nat} {p : Fan n} (l : Layout p) : Arc l → Fin (normalized l).length :=
  let edges := normalized l
  let ends := endpoints l
  fun a => ⟨edges.idxOf (ends a),List.idxOf_lt_length_of_mem (endpoint_member l a)⟩

theorem endpoint_at {n : Nat} {p : Fan n} (l : Layout p) (a : Arc l) :
    (normalized l).get (arcName l a) = endpoints l a :=
  List.getElem_idxOf (List.idxOf_lt_length_of_mem (endpoint_member l a))

theorem shape {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) :
    DeletionPortRaw.Shape l (normalized l) (vertexRank l).encode (arcName l) := by
  have rawSimple := DeletionPortEmission.raw_simple l unique ordered
  let firstShape := DeletionPortEmission.shape l
  have nameInjective : Function.Injective (arcName l) := by
    intro a b same
    have ends : endpoints l a = endpoints l b :=
      (endpoint_at l a).symm.trans ((congrArg (normalized l).get same).trans (endpoint_at l b))
    have equal : (raw l).get (DeletionPortEmission.arcID l a) = (raw l).get (DeletionPortEmission.arcID l b) :=
      (firstShape.endpoint a).trans (ends.trans (firstShape.endpoint b).symm)
    have slots : DeletionPortEmission.arcID l a = DeletionPortEmission.arcID l b :=
      Fin.ext (rawSimple.eq_of_getElem_eq _ _ equal)
    exact (DeletionPortRaw.arcEquiv firstShape).encode_injective slots
  refine ⟨firstShape.vertexLabels,⟨?_,?_⟩,endpoint_at l⟩
  · exact List.pairwise_map.mpr ((DeletionPortEmission.arcs_nodup l).imp
      (fun ne same => ne (nameInjective same)))
  · intro j
    have present : (normalized l).get j ∈ raw l := (permutation l).mem_iff.mp (List.get_mem _ _)
    obtain ⟨a,mem,ends⟩ := List.mem_map.mp present
    have equal := (endpoint_at l a).trans ends
    exact List.mem_map.mpr ⟨a,mem,Fin.ext ((simple l unique ordered).eq_of_getElem_eq _ _ equal)⟩

def masks {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) :
    WitnessEquiv (DeletionPortRaw.RawMask (raw l)) (DeletionPortRaw.RawMask (normalized l)) :=
  (DeletionPortRaw.pullMask (DeletionPortEmission.shape l)).trans
    (DeletionPortRaw.pullMask (shape l unique ordered)).symm

def witnesses {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) (budget : Nat) :
    WitnessEquiv (DeletionPortRaw.RawWords (raw l) budget) (DeletionPortRaw.RawWords (normalized l) budget) :=
  (DeletionPortRaw.typedWitnesses (DeletionPortEmission.shape l) budget).trans
    (DeletionPortRaw.typedWitnesses (shape l unique ordered) budget).symm

theorem witness_slot {n : Nat} {p : Fan n} (l : Layout p) (unique : p.edges.Nodup)
    (ordered : ∀ e ∈ p.edges, e.1 < e.2) (budget : Nat) (w : DeletionPortRaw.RawWords (raw l) budget) (a : Arc l) :
    ((witnesses l unique ordered budget).encode w).val (arcName l a) = w.val (DeletionPortEmission.arcID l a) :=
  congrArg (fun x => w.val (DeletionPortEmission.arcID l x))
    ((DeletionPortRaw.arcEquiv (shape l unique ordered)).decode_encode a)

end NPFormal.DeletionPortNormalization
