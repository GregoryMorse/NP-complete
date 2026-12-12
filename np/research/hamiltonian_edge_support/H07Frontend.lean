import DegreeTwoHamiltonian
import DegreeThreeHamiltonian
import NPFormal.BidirectedHamiltonian

namespace NPFormal.H07Frontend

open SupportedArcs PairLocalDecision PermutationMatrix HamiltonianMatrix
open TraversalSymmetry

def neighbors {n : Nat} (a : Adj n) (u : Fin n) : List (Fin n) :=
  (List.finRange n).filter (a u)

theorem is_neighbor {n : Nat} (a : Adj n) (u v : Fin n) :
    v ∈ neighbors a u ↔ a u v = true := by
  simp [neighbors]

def key {n : Nat} (a : Adj n) (u : Fin n) : Nat :=
  (neighbors a u).length * n + u.val

private def consider {A : Type} (score : A → Nat) (winner option : A) : A :=
  if score option < score winner then option else winner

private theorem consider_bounds {A : Type} (score : A → Nat) (winner option : A) :
    score (consider score winner option) ≤ score winner ∧
      score (consider score winner option) ≤ score option := by
  unfold consider
  split <;> omega

private theorem scan_bounds {A : Type} (score : A → Nat) (seed : A) (options : List A) :
    score (options.foldl (consider score) seed) ≤ score seed ∧
      ∀ a ∈ options, score (options.foldl (consider score) seed) ≤ score a := by
  induction options generalizing seed with
  | nil => simp
  | cons option rest ih =>
      let step := consider score seed option
      have prev := consider_bounds score seed option
      have tail := ih step
      refine ⟨Nat.le_trans tail.1 prev.1, ?_⟩
      intro a member
      rcases List.mem_cons.mp member with rfl | after
      · exact Nat.le_trans tail.1 prev.2
      · exact tail.2 a after

def anchor {n : Nat} (a : Adj n) (positive : 0 < n) : Fin n :=
  (List.finRange n).foldl (consider (key a)) ⟨0, positive⟩

theorem anchor_minimum {n : Nat} (a : Adj n) (positive : 0 < n) (u : Fin n) :
    key a (anchor a positive) ≤ key a u :=
  (scan_bounds (key a) ⟨0, positive⟩ (List.finRange n)).2 u (List.mem_finRange u)

theorem key_order {n : Nat} (a : Adj n) (u v : Fin n) :
    key a u ≤ key a v ↔ (neighbors a u).length < (neighbors a v).length ∨
      ((neighbors a u).length = (neighbors a v).length ∧ u.val ≤ v.val) := by
  have smaller (l r : Fin n) (strict : (neighbors a l).length < (neighbors a r).length) :
      key a l < key a r := by
    have bound := Nat.mul_le_mul_right n (Nat.succ_le_of_lt strict)
    rw [Nat.succ_mul] at bound
    have limit := l.isLt
    unfold key
    omega
  constructor
  · intro order
    rcases Nat.lt_trichotomy (neighbors a u).length (neighbors a v).length with lt | eq | gt
    · exact Or.inl lt
    · exact Or.inr ⟨eq, by simpa [key, eq] using order⟩
    · exact (Nat.not_lt_of_ge order (smaller v u gt)).elim
  · rintro (less | ⟨eq, le⟩)
    · exact Nat.le_of_lt (smaller u v less)
    · simpa only [key, eq, Nat.add_le_add_iff_left] using le

theorem degree_two_certificate {n : Nat} (a : Adj n) (u l r : Fin n)
    (row : neighbors a u = [l,r]) :
    DegreeTwoHamiltonian.Neighbors a u l r := by
  have ordered : (neighbors a u).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  rw [row] at ordered
  refine ⟨(List.pairwise_cons.mp ordered).1 r (by simp),
    (is_neighbor a u l).mp (by simp [row]),
    (is_neighbor a u r).mp (by simp [row]), ?_⟩
  intro x edge
  have member := (is_neighbor a u x).mpr edge
  simpa [row] using member

theorem degree_three_certificate {n : Nat} (a : Adj n) (u l c r : Fin n)
    (row : neighbors a u = [l,c,r]) :
    DegreeThreeHamiltonian.Neighbors a u l c r := by
  have ordered : (neighbors a u).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange n).filter _
  rw [row] at ordered
  have first := List.pairwise_cons.mp ordered
  have middle := List.pairwise_cons.mp first.2
  refine ⟨first.1 c (by simp), middle.1 r (by simp),
    (is_neighbor a u l).mp (by simp [row]),
    (is_neighbor a u r).mp (by simp [row]), ?_⟩
  intro x edge
  have member := (is_neighbor a u x).mpr edge
  simpa [row] using member

abbrev Instance := SymmetricGraphs.Instance
abbrev SourceSolutions (g : Instance) := Solutions SymmetricGraphs.problem g
abbrev TargetSolutions (g : HamiltonianEncoding.Instance) := Solutions HamiltonianEncoding.problem g

structure Output (g : Instance) where
  target : HamiltonianEncoding.Instance
  witnesses : WitnessEquiv (SourceSolutions g) (TargetSolutions target)

def emptyTarget : HamiltonianEncoding.Instance :=
  ⟨0, true, fun x => Fin.elim0 x⟩

def emptyOutput (g : Instance) (empty : SourceSolutions g → False) : Output g :=
  let noTarget (w : TargetSolutions emptyTarget) :=
    HamiltonianEncoding.small_source emptyTarget (by decide) w
  ⟨emptyTarget, ⟨fun w => (empty w).elim, fun w => (noTarget w).elim,
    fun w => (empty w).elim, fun w => (noTarget w).elim⟩⟩

theorem insufficient_degree (g : Instance) (large : 3 ≤ g.n) (a b : Fin g.n)
    (only : ∀ v, g.adjacent a v = true → v = b) (w : SourceSolutions g) : False := by
  let p := (BidirectedHamiltonian.sourceWitnesses g large).encode w
  exact TraversalNeighbors.degree_one_impossible large g.adjacent g.symmetric a b only
    p.val.val p.val.property.2

def assemble (g : Instance) (large : 3 ≤ g.n) (adj : Adj g.n)
    (codec : WitnessEquiv (CanonicalCycles large g.adjacent)
      (RootedCycles (show 2 ≤ g.n by omega) adj)) : Output g := by
  let target : HamiltonianEncoding.Instance := ⟨g.n, true, adj⟩
  have short : 2 ≤ g.n := by omega
  let targetWitnesses : WitnessEquiv (TargetSolutions target) (RootedCycles short adj) :=
    (HamiltonianEncoding.sourceWitnesses target short).trans (directedWitnesses short adj)
  exact ⟨target, ((BidirectedHamiltonian.sourceWitnesses g large).trans codec).trans targetWitnesses.symm⟩

def compact (g : Instance) (large : 3 ≤ g.n) (a l r : Fin g.n)
    (certificate : DegreeTwoHamiltonian.Neighbors g.adjacent a l r) : Output g :=
  assemble g large (masked (DegreeTwoHamiltonian.permission a l r) g.adjacent)
    (DegreeTwoHamiltonian.witnesses large g.adjacent g.symmetric a l r certificate)

def compactThree (g : Instance) (large : 3 ≤ g.n) (a l c r : Fin g.n)
    (certificate : DegreeThreeHamiltonian.Neighbors g.adjacent a l c r) : Output g :=
  assemble g large (masked (DegreeThreeHamiltonian.permission a l r) g.adjacent)
    (DegreeThreeHamiltonian.witnesses large g.adjacent g.symmetric a l c r certificate)

def compile (g : Instance) : Option (Output g) :=
  if large : 3 ≤ g.n then
    let a := anchor g.adjacent (by omega)
    match selected : neighbors g.adjacent a with
    | [] => some (emptyOutput g (insufficient_degree g large a a (by
        intro v edge
        have member := (is_neighbor g.adjacent a v).mpr edge
        simp [selected] at member)))
    | [b] => some (emptyOutput g (insufficient_degree g large a b (by
        intro v edge
        have member := (is_neighbor g.adjacent a v).mpr edge
        simpa [selected] using member)))
    | [l,r] => some (compact g large a l r
        (degree_two_certificate g.adjacent a l r selected))
    | [l,c,r] => some (compactThree g large a l c r
        (degree_three_certificate g.adjacent a l c r selected))
    | _ => none
  else some (emptyOutput g (HamiltonianEncoding.small_source (SymmetricGraphs.graph g) (by
    change ¬3 ≤ g.n
    exact large)))

theorem compact_size (g : Instance) (large : 3 ≤ g.n) (a l r : Fin g.n)
    (c : DegreeTwoHamiltonian.Neighbors g.adjacent a l r)
    (simple : ∀ u, g.adjacent u u = false) :
    (compact g large a l r c).target.n = g.n ∧
    (HamiltonianBounds.arcs (compact g large a l r c).target.adjacent).length =
      2 * (FiniteGraphCounts.edges g.adjacent).length - 2 :=
  ⟨rfl, DegreeTwoHamiltonian.parameters g.adjacent g.symmetric simple a l r c⟩

theorem compact_three_size (g : Instance) (large : 3 ≤ g.n) (a l c r : Fin g.n)
    (certificate : DegreeThreeHamiltonian.Neighbors g.adjacent a l c r)
    (simple : ∀ u, g.adjacent u u = false) :
    (compactThree g large a l c r certificate).target.n = g.n ∧
    (HamiltonianBounds.arcs (compactThree g large a l c r certificate).target.adjacent).length =
      2 * (FiniteGraphCounts.edges g.adjacent).length - 2 :=
  ⟨rfl, DegreeThreeHamiltonian.parameters g.adjacent g.symmetric simple a l r
    certificate.left_edge certificate.right_edge⟩

theorem witness_count (g : Instance) (out : Output g)
    [BEq (TargetSolutions out.target)] [LawfulBEq (TargetSolutions out.target)]
    (source : Enumeration (SourceSolutions g)) (target : Enumeration (TargetSolutions out.target)) :
    source.values.length = target.values.length :=
  witness_count_eq out.witnesses source target


theorem compact_matches_extremes (g : Instance) (large : 3 ≤ g.n) (a l r : Fin g.n)
    (c : DegreeTwoHamiltonian.Neighbors g.adjacent a l r)
    (simple : ∀ u, g.adjacent u u = false) :
    (compact g large a l r c).target.adjacent =
      masked (DegreeThreeHamiltonian.permission a l r) g.adjacent := by
  funext u v
  change masked (DegreeTwoHamiltonian.permission a l r) g.adjacent u v = _
  cases present : g.adjacent u v
  · simp [masked,present]
  · have same := (DegreeTwoHamiltonian.dropped_pair g.adjacent g.symmetric simple a l r c u v present).trans
      (DegreeThreeHamiltonian.dropped_arcs a l r u v).symm
    cases old : DegreeTwoHamiltonian.permission a l r u v <;>
      cases new : DegreeThreeHamiltonian.permission a l r u v <;>
      simp [present, masked, old, new] at *

end NPFormal.H07Frontend
