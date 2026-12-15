import AtlasPairs
import MatchingTransfers

set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.AtlasMatch
open AtlasPairs MatchingPorts SubsetDuality

/-- The three candidate graphs use precisely the original triple indices. -/
def route (kind : Kind) : ParsimoniousReduction perfectProblem (problem kind) :=
  (MatchingTransfers.perfectToPacking.trans SetPackingBridge.toIndependent).trans
    (reduction .independent kind)

def graph (kind : Kind) (p : Perfect) : Instance :=
  output .independent kind ⟨SetPackingBridge.graph (MatchingTransfers.packing p.threshold),p.q⟩

theorem dimensions (kind : Kind) (p : Perfect) :
    (route kind).map p = graph kind p ∧ (graph kind p).graph.n = p.rows.length ∧
    (graph kind p).bound = (if isCover kind then (p.rows.length : Int)-p.q else p.q) := by
  cases kind <;> exact ⟨rfl,rfl,rfl⟩

def conflict (p : Perfect) (i j : Fin p.rows.length) : Prop :=
  ∃ a, p.layout.position a i = p.layout.position a j

def entries (kind : Kind) (p : Perfect) : List (Pair p.rows.length) :=
  FiniteGraphCounts.edges (graph kind p).graph.adjacent

theorem edge (kind : Kind) (p : Perfect) (i j : Fin p.rows.length) (lt : i.val < j.val) :
    (i,j) ∈ entries kind p ↔
      (if isClique kind then ¬conflict p i j else conflict p i j) := by
  have ne : i ≠ j := by intro eq; subst j; omega
  have plain := (SetPackingBridge.graph_overlap (MatchingTransfers.packing p.threshold) i j ne)
  have contact := MatchingTransfers.packing_overlap p.threshold i j
  have e := (member (graph kind p).graph.adjacent i j).trans (and_iff_right lt)
  apply e.trans
  cases kind with
  | independent | cover =>
    change (SetPackingBridge.graph (MatchingTransfers.packing p.threshold)).adjacent i j = true ↔ conflict p i j
    rw [plain]
    exact contact
  | clique =>
    change (GraphComplements.complement (SetPackingBridge.graph (MatchingTransfers.packing p.threshold))).adjacent i j = true ↔ ¬conflict p i j
    erw [GraphComplements.offdiagonal (SetPackingBridge.graph (MatchingTransfers.packing p.threshold)) i j ne, plain]
    exact (by simp : (!SetPackingBridge.overlap (MatchingTransfers.packing p.threshold) i j) = true ↔
      ¬SetPackingBridge.overlap (MatchingTransfers.packing p.threshold) i j = true).trans (not_congr contact)

/-- Can the two triples both be taken, before the size constraint?
    In vertex cover these are the two omitted vertices. -/
def compatible {n : Nat} (kind : Kind) (xs : List (Pair n)) (i j : Fin n) : Prop :=
  if isClique kind then (i,j) ∈ xs else (i,j) ∉ xs

def Faithful (kind : Kind) (p : Perfect) (xs : List (Pair p.rows.length)) : Prop :=
  ∀ i j, i.val < j.val → (compatible kind xs i j ↔ ¬conflict p i j)

theorem attains (kind : Kind) (p : Perfect) : Faithful kind p (entries kind p) := by
  intro i j lt
  unfold compatible
  rw [edge _ _ _ _ lt]
  cases kind <;> rfl

theorem minimum (kind : Kind) (p : Perfect) (other : List (Pair p.rows.length))
    (ok : Faithful kind p other) :
    entries kind p ⊆ other ∧ (entries kind p).length ≤ other.length := by
  classical
  apply least (distinct (graph kind p).graph.adjacent)
  rintro ⟨i,j⟩ h
  have lt := ((member (graph kind p).graph.adjacent i j).mp h).1
  have same := (attains kind p i j lt).trans (ok i j lt).symm
  unfold compatible at same
  cases kind with
  | clique => exact same.mp h
  | independent | cover => exact Classical.byContradiction fun miss => same.mpr miss h

theorem counts (kind : Kind) (p : Perfect)
    (a : Enumeration (Solutions perfectProblem p)) (b : Enumeration (Solutions (problem kind) (graph kind p))) :
    a.values.length = b.values.length := AtlasPairs.counts (route kind) p a b

/-- A capacity reservation is independent of which triples actually occur.
    A layout on a no-instance must also have room for k disjoint triples. -/
def Room (k u : Nat) : Prop :=
  ∃ f : Fin (3*k) → Fin u, ∀ i j, f i = f j → i = j

theorem room_iff (k u : Nat) : Room k u ↔ 3*k ≤ u := by
  constructor
  · rintro ⟨f, inj⟩
    exact FiniteGraphCounts.retained_vertices f inj
  · intro h
    exact ⟨fun i => i.castLE h, fun i j eq => Fin.ext (congrArg (@Fin.val u) eq)⟩

def coordinates (p : Threshold) := p.layout.x + p.layout.y + p.layout.z

theorem reservation (p : Perfect) :
    Room p.q (x3c p).cover.elements ∧ Room p.q (coordinates p.threshold) := by
  rw [room_iff,room_iff,(x3c_dimensions p).1]
  change 3*p.q ≤ 3*p.q ∧ 3*p.q ≤ p.q+p.q+p.q
  omega

theorem capacity (p : Perfect) (u : Nat) (space : Room p.q u) :
    (x3c p).cover.elements ≤ u ∧ coordinates p.threshold ≤ u := by
  have bound := (room_iff _ _).mp space
  rw [(x3c_dimensions p).1]
  change 3*p.q ≤ u ∧ p.q+p.q+p.q ≤ u
  omega

theorem selected_room (p : Threshold) (w : Fin p.layout.rows.length → Bool)
    (good : thresholdValid p w) : Room (selected w).length (coordinates p) := by
  have x : (selected w).length ≤ p.layout.x := selected_capacity _ _ (good.2 .x)
  have y : (selected w).length ≤ p.layout.y := selected_capacity _ _ (good.2 .y)
  have z : (selected w).length ≤ p.layout.z := selected_capacity _ _ (good.2 .z)
  rw [room_iff,coordinates]
  omega

theorem capacity_counts (p : Perfect) (a : Enumeration (Solutions perfectProblem p))
    (b : Enumeration (Solutions UniformThreeCover.problem (x3c p)))
    (c : Enumeration (Solutions thresholdProblem p.threshold)) :
    a.values.length = b.values.length ∧ a.values.length = c.values.length :=
  ⟨AtlasPairs.counts toX3C p a b, AtlasPairs.counts toThreshold p a c⟩

end NPFormal.AtlasMatch
