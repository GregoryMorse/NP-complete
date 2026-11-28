import NPFormal.VertexSubsets
import NPFormal.SignedWidths
import NPFormal.FiniteGraphCounts
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetDuality
open VertexSubsets GraphComplements

inductive Kind where
  | independent | cover | clique
  deriving DecidableEq, BEq, Repr

def isClique : Kind → Bool
  | .clique => true
  | _ => false

def isCover : Kind → Bool
  | .cover => true
  | _ => false

def graphFlip (source target : Kind) := isClique source != isClique target
def setFlip (source target : Kind) := isCover source != isCover target

structure Instance where
  graph : SymmetricGraphs.Instance
  bound : Int

def valid (kind : Kind) (p : Instance) (w : Fin p.graph.n → Bool) : Prop :=
  match kind with
  | .independent => p.bound≤(card w : Int) ∧ independent p.graph w
  | .cover => (card w : Int)≤p.bound ∧ cover p.graph w
  | .clique => p.bound≤(card w : Int) ∧ clique p.graph w

def problem (kind : Kind) : Problem where
  Instance := Instance
  Witness p := Fin p.graph.n → Bool
  valid := valid kind

/-- Keeping the order definitionally unchanged avoids witness casts. -/
def toggleGraph (flip : Bool) (g : SymmetricGraphs.Instance) : SymmetricGraphs.Instance where
  n := g.n
  adjacent u v := if flip then (complement g).adjacent u v else g.adjacent u v
  symmetric u v := by
    cases flip with
    | false => exact g.symmetric u v
    | true => exact (complement g).symmetric u v

theorem toggle_false (g : SymmetricGraphs.Instance) : toggleGraph false g=g := rfl
theorem toggle_true (g : SymmetricGraphs.Instance) : toggleGraph true g=complement g := rfl

def output (source target : Kind) (p : Instance) : Instance where
  graph := toggleGraph (graphFlip source target) p.graph
  bound := if setFlip source target then (p.graph.n : Int)-p.bound else p.bound

def convert {n : Nat} (source target : Kind) (w : Fin n → Bool) : Fin n → Bool :=
  if setFlip source target then negate w else w

theorem convert_involution {n : Nat} (source target : Kind) (w : Fin n → Bool) :
    convert source target (convert source target w)=w := by
  unfold convert
  cases setFlip source target <;> simp only [Bool.false_eq_true,ite_false,ite_true,negate_negate]

theorem at_least_duality {n : Nat} (w : Fin n → Bool) (k : Int) :
    k≤(card w : Int) ↔ (card (negate w) : Int)≤(n : Int)-k := by
  have total := complement_card w
  omega

theorem semantics (source target : Kind) (p : Instance) (w : Fin p.graph.n → Bool) :
    valid source p w ↔ valid target (output source target p) (convert source target w) := by
  cases source <;> cases target
  · rfl
  · change (p.bound≤(card w : Int) ∧ independent p.graph w) ↔
      ((card (negate w) : Int)≤(p.graph.n : Int)-p.bound ∧ cover p.graph (negate w))
    rw [at_least_duality,cover_negate_independent,negate_negate]
  · change (p.bound≤(card w : Int) ∧ independent p.graph w) ↔
      (p.bound≤(card w : Int) ∧ clique (complement p.graph) w)
    rw [independent_complement_clique]
  · change ((card w : Int)≤p.bound ∧ cover p.graph w) ↔
      ((p.graph.n : Int)-p.bound≤(card (negate w) : Int) ∧ independent p.graph (negate w))
    rw [threshold_duality,cover_negate_independent]
  · rfl
  · change ((card w : Int)≤p.bound ∧ cover p.graph w) ↔
      ((p.graph.n : Int)-p.bound≤(card (negate w) : Int) ∧ clique (complement p.graph) (negate w))
    rw [threshold_duality,cover_negate_independent,independent_complement_clique]
    rfl
  · change (p.bound≤(card w : Int) ∧ clique p.graph w) ↔
      (p.bound≤(card w : Int) ∧ independent (complement p.graph) w)
    rw [clique_complement_independent]
  · change (p.bound≤(card w : Int) ∧ clique p.graph w) ↔
      ((card (negate w) : Int)≤(p.graph.n : Int)-p.bound ∧ cover (complement p.graph) (negate w))
    have double : independent (complement p.graph) (negate (negate w)) ↔
        independent (complement p.graph) w :=
      Iff.of_eq (congrArg (fun z : Fin p.graph.n → Bool => independent (complement p.graph) z)
        (negate_negate w))
    exact and_congr (at_least_duality w p.bound)
      ((clique_complement_independent p.graph w).trans
        (((cover_negate_independent (complement p.graph) (negate w)).trans double).symm))
  · rfl

def reduction (source target : Kind) : ParsimoniousReduction (problem source) (problem target) where
  map := output source target
  witnesses p := {
    encode w := ⟨convert source target w.val,(semantics source target p w.val).mp w.property⟩
    decode w := ⟨convert source target w.val,(semantics source target p (convert source target w.val)).mpr
      (by
        have same := congrArg (fun z : Fin p.graph.n → Bool => valid target (output source target p) z)
          (convert_involution source target w.val)
        exact Eq.mpr same w.property)⟩
    decode_encode w := Subtype.ext (convert_involution source target w.val)
    encode_decode w := Subtype.ext (convert_involution source target w.val) }

theorem count_eq (source target : Kind) (p : Instance)
    [BEq (Solutions (problem target) (output source target p))]
    [LawfulBEq (Solutions (problem target) (output source target p))]
    (original : Enumeration (Solutions (problem source) p))
    (transformed : Enumeration (Solutions (problem target) (output source target p))) :
    original.values.length=transformed.values.length := by
  let equivalence : WitnessEquiv (Solutions (problem source) p)
      (Solutions (problem target) (output source target p)) := (reduction source target).witnesses p
  exact witness_count_eq equivalence original transformed

end NPFormal.SubsetDuality
