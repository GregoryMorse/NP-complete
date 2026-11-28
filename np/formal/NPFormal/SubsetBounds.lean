import NPFormal.SubsetDuality
set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace NPFormal.SubsetBounds
open SubsetDuality GraphComplements

structure Parameters where
  vertices : Nat
  edges : Nat
  threshold : Int
  thresholdBits : Nat
  vertexIdBits : Nat
  witnessBits : Nat
  kind : Kind
  atMost : Bool

def parameters (kind : Kind) (p : Instance) : Parameters where
  vertices := p.graph.n
  edges := edgeCount p.graph
  threshold := p.bound
  thresholdBits := SignedWidths.width p.bound
  vertexIdBits := BinaryWidths.width (p.graph.n-1)
  witnessBits := p.graph.n
  kind := kind
  atMost := isCover kind

theorem output_edges (source target : Kind) (p : Instance) :
    edgeCount (output source target p).graph=
      if graphFlip source target then p.graph.n*(p.graph.n-1)/2-edgeCount p.graph else edgeCount p.graph := by
  change edgeCount (toggleGraph (graphFlip source target) p.graph)=_
  cases graphFlip source target with
  | false => rfl
  | true => exact edge_count p.graph

theorem output_parameters (source target : Kind) (p : Instance) :
    let k := if setFlip source target then (p.graph.n : Int)-p.bound else p.bound
    let result := parameters target (output source target p)
    result.vertices=p.graph.n ∧
      result.edges=(if graphFlip source target then p.graph.n*(p.graph.n-1)/2-edgeCount p.graph else edgeCount p.graph) ∧
      result.threshold=k ∧ result.thresholdBits=SignedWidths.width k ∧
      result.vertexIdBits=BinaryWidths.width (p.graph.n-1) ∧ result.witnessBits=p.graph.n ∧
      result.kind=target ∧ result.atMost=isCover target := by
  exact ⟨rfl,output_edges source target p,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem threshold_width_growth (source target : Kind) (p : Instance) :
    (parameters target (output source target p)).thresholdBits≤
      max (SignedWidths.width (p.graph.n : Int)) (SignedWidths.width p.bound)+1 := by
  change SignedWidths.width (if setFlip source target then (p.graph.n : Int)-p.bound else p.bound)≤_
  cases setFlip source target with
  | true => exact SignedWidths.subtract_width _ _
  | false =>
    change SignedWidths.width p.bound≤_
    have lower := Nat.le_max_right (SignedWidths.width (p.graph.n : Int)) (SignedWidths.width p.bound)
    omega

/-- A coordinate minimum with explicit retained vertices and fixed integer encoding. -/
theorem format_optimum (source target : Kind) (p : Instance) (N b idBits : Nat)
    (retain : Fin p.graph.n → Fin N) (injective : ∀ a c, retain a=retain c → a=c)
    (sameThreshold : Int) (thresholdEqual : sameThreshold=(output source target p).bound)
    (positiveBits : 0<b) (thresholdFits : SignedWidths.fits sameThreshold b)
    (positiveIds : 0<idBits) (idFits : N-1<2^idBits) :
    (parameters target (output source target p)).vertices≤N ∧
      (parameters target (output source target p)).thresholdBits≤b ∧
      (parameters target (output source target p)).vertexIdBits≤idBits := by
  have vertices := FiniteGraphCounts.retained_vertices retain injective
  have threshold := SignedWidths.minimum sameThreshold b positiveBits thresholdFits
  have ids := BinaryWidths.minimum (p.graph.n-1) idBits positiveIds
    (Nat.lt_of_le_of_lt (Nat.sub_le_sub_right vertices 1) idFits)
  refine ⟨vertices,?_,ids⟩
  change SignedWidths.width (output source target p).bound≤b
  exact thresholdEqual ▸ threshold

end NPFormal.SubsetBounds
