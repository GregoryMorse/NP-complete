import PairLocalDecision
import OrbitSelection

namespace NPFormal.PairLocalExact

open PermutationMatrix HamiltonianMatrix TraversalSymmetry SupportedArcs PairLocalDecision

def Correct {n : Nat} (large : 3 ≤ n) (mask : Adj n) : Prop :=
  ∀ a : Adj n, (∀ u v, a u v = a v u) → (∀ u, a u u = false) →
    Nonempty (WitnessEquiv (CanonicalCycles large a)
      (RootedCycles (show 2 ≤ n by omega) (masked mask a)))

def UniqueOrientation {n : Nat} (mask : Adj n) : Prop :=
  ∀ p : Permutation n, Traversal mask (reverse p).val ↔ ¬ Traversal mask p.val

theorem decision_of_exact {n : Nat} (large : 3 ≤ n) (mask : Adj n) (correct : Correct large mask) :
    PairLocalDecision.Correct large mask := by
  intro a sym simple
  obtain ⟨codec⟩ := correct a sym simple
  exact ⟨fun ⟨p⟩ => ⟨codec.encode p⟩, fun ⟨p⟩ => ⟨codec.decode p⟩⟩

private theorem reverse_ne {n : Nat} (large : 3 ≤ n) (p : Permutation n) : reverse p ≠ p := by
  intro equal
  have toggle := reverse_orientation large p
  rw [equal] at toggle
  by_cases mark : Oriented (show 2 ≤ n by omega) p.val
  · exact (toggle.mp mark) mark
  · exact mark (toggle.mpr mark)

theorem canonicalRingUnique {n : Nat} (large : 3 ≤ n) (p : Permutation n)
    (x y : CanonicalCycles large (HamiltonianRing.adjacent p)) : x = y := by
  let root := HamiltonianRing.rooted (show 2 ≤ n by omega) p
  have xCase : x.val.val = root ∨ x.val.val = reverse root :=
    HamiltonianRing.rooted_orientations large p x.val.val x.val.property.1 x.val.property.2
  have yCase : y.val.val = root ∨ y.val.val = reverse root :=
    HamiltonianRing.rooted_orientations large p y.val.val y.val.property.1 y.val.property.2
  rcases xCase with xAt | xAt <;> rcases yCase with yAt | yAt
  · exact Subtype.ext (Subtype.ext (xAt.trans yAt.symm))
  · have orientX : Oriented (show 2 ≤ n by omega) root.val := xAt ▸ x.property
    have orientY : Oriented (show 2 ≤ n by omega) (reverse root).val := yAt ▸ y.property
    exact ((reverse_orientation large root).mp orientY orientX).elim
  · have orientX : Oriented (show 2 ≤ n by omega) (reverse root).val := xAt ▸ x.property
    have orientY : Oriented (show 2 ≤ n by omega) root.val := yAt ▸ y.property
    exact ((reverse_orientation large root).mp orientX orientY).elim
  · exact Subtype.ext (Subtype.ext (xAt.trans yAt.symm))

theorem unique_of_correct {n : Nat} (large : 3 ≤ n) (mask : Adj n)
    (correct : Correct large mask) : UniqueOrientation mask := by
  intro p
  have short : 2 ≤ n := by omega
  have hasOne := (correct_iff_orients large mask).mp (decision_of_exact large mask correct) p
  constructor
  · intro reverseGood forwardGood
    let a := HamiltonianRing.adjacent p
    let root := HamiltonianRing.rooted short p
    have travel : Traversal a root.val :=
      (HamiltonianRing.rooted_acceptance short a p).1.mpr (HamiltonianRing.walks p)
    have rootMask : Traversal mask root.val :=
      (HamiltonianRing.rooted_acceptance short mask p).1.mpr forwardGood
    have revMask : Traversal mask (reverse root).val :=
      (HamiltonianRing.rooted_acceptance short mask p).2.mpr reverseGood
    let x : RootedCycles short (masked mask a) :=
      ⟨root, HamiltonianRing.rooted_root short p, (mask_traversal mask a root).mpr ⟨travel, rootMask⟩⟩
    let y : RootedCycles short (masked mask a) :=
      ⟨reverse root, reverse_rooted short root (HamiltonianRing.rooted_root short p),
        (mask_traversal mask a (reverse root)).mpr
          ⟨reverse_traversal short a (HamiltonianRing.symmetric p) root travel, revMask⟩⟩
    obtain ⟨codec⟩ := correct a (HamiltonianRing.symmetric p) (HamiltonianRing.loopless short p)
    have equal : x = y :=
      by simpa only [codec.encode_decode] using
        congrArg codec.encode (canonicalRingUnique large p (codec.decode x) (codec.decode y))
    have same : root = reverse root :=
      congrArg (fun c : RootedCycles short (masked mask a) => c.val) equal
    exact reverse_ne large root same.symm
  · intro absent
    exact hasOne.resolve_left absent

private def traversalDecidable {n : Nat} (a : Adj n) (p : Permutation n) :
    Decidable (Traversal a p.val) :=
  decidable_of_iff ((List.finRange n).all (fun i => a (p.val i) (p.val (next i))) = true)
    (by simp [Traversal, List.all_eq_true])

def maskedWitnesses {n : Nat} (large : 2 ≤ n) (mask a : Adj n) :
    WitnessEquiv {p : RootedCycles large a // Traversal mask p.val.val}
      (RootedCycles large (masked mask a)) where
  encode p := ⟨p.val.val, p.val.property.1, (mask_traversal mask a p.val.val).mpr
    ⟨p.val.property.2, p.property⟩⟩
  decode p :=
    let conditions := (mask_traversal mask a p.val).mp p.property.2
    ⟨⟨p.val, p.property.1, conditions.1⟩, conditions.2⟩
  decode_encode _ := rfl
  encode_decode _ := rfl

def exactOnSource {n : Nat} (large : 3 ≤ n) (mask a : Adj n)
    (sym : ∀ u v, a u v = a v u)
    (one : ∀ p : Permutation n, Traversal a p.val →
      (Traversal mask (reverse p).val ↔ ¬ Traversal mask p.val)) :
    WitnessEquiv (CanonicalCycles large a)
      (RootedCycles (show 2 ≤ n by omega) (masked mask a)) := by
  have short : 2 ≤ n := by omega
  let base := fun p : RootedCycles short a => Oriented short p.val.val
  let accepted := fun p : RootedCycles short a => Traversal mask p.val.val
  letI : DecidablePred base := fun p => inferInstanceAs
    (Decidable ((p.val.val (first n short)).val < (p.val.val (last n short)).val))
  letI : DecidablePred accepted := fun p => traversalDecidable mask p.val
  let turn := flip large a sym
  have baseToggle (p : RootedCycles short a) : base (turn p) ↔ ¬ base p :=
    reverse_orientation large p.val
  have acceptToggle (p : RootedCycles short a) : accepted (turn p) ↔ ¬ accepted p :=
    one p.val p.property.2
  exact (OrbitSelection.between turn (flip_flip large a sym) base accepted baseToggle acceptToggle).trans
    (maskedWitnesses short mask a)

def exactWitnesses {n : Nat} (large : 3 ≤ n) (mask a : Adj n)
    (sym : ∀ u v, a u v = a v u) (one : UniqueOrientation mask) :
    WitnessEquiv (CanonicalCycles large a)
      (RootedCycles (show 2 ≤ n by omega) (masked mask a)) :=
  exactOnSource large mask a sym (fun p _ => one p)

theorem correct_iff_unique {n : Nat} (large : 3 ≤ n) (mask : Adj n) :
    Correct large mask ↔ UniqueOrientation mask :=
  ⟨unique_of_correct large mask, fun unique a sym _ => ⟨exactWitnesses large mask a sym unique⟩⟩

end NPFormal.PairLocalExact
