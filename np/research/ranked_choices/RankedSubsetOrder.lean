import RankedFifteenSubset
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.RankedSubsetOrder
open SubsetDuality (Kind Instance problem valid convert output)
open SubsetRows (conflicts source_characterization cardinalCondition edgeCondition)
open SubsetCountBounds (models equivalent_count)
open RankedFifteenBounds (amount positive)
open BitThresholdRank (tail Words)

def minimumThreshold (kind : Kind) (p : Instance) : Nat := (output kind .independent p).bound.toNat

theorem empty_conflicts (kind : Kind) (p : Instance) (empty : conflicts kind p=[])
    (w : Fin p.graph.n → Bool) : valid kind p w ↔
      minimumThreshold kind p≤VertexSubsets.card (convert kind .independent w) := by
  have enough := (source_characterization kind p w)
  have edge : edgeCondition kind p w := by simp [edgeCondition,empty]
  rw [enough,and_iff_left edge]
  unfold minimumThreshold
  rw [Int.toNat_le]
  cases kind
  · rfl
  · exact VertexSubsets.threshold_duality w p.bound
  · rfl

def emptyCode (kind : Kind) (p : Instance) (empty : conflicts kind p=[]) :
    WitnessEquiv (Solutions (problem kind) p) (Words p.graph.n (minimumThreshold kind p)) :=
  let e : WitnessEquiv (Fin p.graph.n → Bool) (Fin p.graph.n → Bool) := {
    encode := convert kind .independent
    decode := convert kind .independent
    decode_encode := SubsetDuality.convert_involution kind .independent
    encode_decode := SubsetDuality.convert_involution kind .independent }
  e.restrict _ _ (empty_conflicts kind p empty)

theorem empty_count (kind : Kind) (p : Instance) (h : conflicts kind p=[]) :
    models kind p=tail p.graph.n (minimumThreshold kind p) := by
  simpa only [finEnumeration,List.length_finRange] using
    equivalent_count kind p ((emptyCode kind p h).trans (BitThresholdRank.rank _ _)) (finEnumeration _)

theorem legal_threshold (n k : Nat) (live : 0<tail n k) : k≤n := by
  obtain ⟨w,ok⟩ := (BitThresholdRank.rank n k).decode ⟨0,live⟩
  have cap : VertexSubsets.card w≤n := by
    simpa [VertexSubsets.card,FiniteRegions.card] using List.length_filter_le w (List.finRange n)
  omega

def edgeless (n k : Nat) : Instance := ⟨⟨n,fun _ _ => false,fun _ _ => rfl⟩,k⟩

def smallTarget (kind : Kind) (n k : Nat) : Instance := output .independent kind (edgeless n k)

theorem edgeless_valid (n k : Nat) (w : Fin n → Bool) :
    valid .independent (edgeless n k) w ↔ k≤VertexSubsets.card w := by
  change (((k : Nat) : Int)≤(VertexSubsets.card w : Int) ∧ VertexSubsets.independent (edgeless n k).graph w) ↔ _
  simp [VertexSubsets.independent,edgeless]

def smallCode (kind : Kind) (n k : Nat) :
    WitnessEquiv (Fin (tail n k)) (Solutions (problem kind) (smallTarget kind n k)) :=
  (BitThresholdRank.rank n k).symm.trans
    (((WitnessEquiv.refl _).restrict _ _ (fun w => (edgeless_valid n k w).symm)).trans
      ((SubsetDuality.reduction .independent kind).witnesses (edgeless n k)))

def test (b k : Nat) : Bool := tail (b+4) k==amount b
def boundary (b : Nat) : Option Nat := (List.range (b+5)).find? (test b)

theorem boundary_count (b k : Nat) (seen : boundary b=some k) : tail (b+4) k=amount b := by
  have fits : test b k=true := List.find?_some seen
  exact eq_of_beq fits

theorem no_boundary (b : Nat) (absent : boundary b=none) (k : Nat) : tail (b+4) k≠amount b := by
  intro same
  have fits := legal_threshold (b+4) k (same ▸ positive b)
  have off := List.find?_eq_none.mp absent k (List.mem_range.mpr (by omega))
  exact off (beq_iff_eq.mpr same)

def target (kind : Kind) (b : Nat) : Instance :=
  match boundary b with
  | some k => smallTarget kind (b+4) k
  | none => RankedFifteenSubset.target kind b

def code (kind : Kind) (b : Nat) : WitnessEquiv (Fin (amount b)) (Solutions (problem kind) (target kind b)) := by
  unfold target
  split
  · next k h =>
    exact (WitnessEquiv.finCast (boundary_count b k h).symm).trans (smallCode kind (b+4) k)
  · exact RankedFifteenSubset.code kind b

theorem count_target (kind : Kind) (b : Nat) : models kind (target kind b)=amount b := by
  simpa only [finEnumeration,List.length_finRange] using
    equivalent_count kind _ (code kind b).symm (finEnumeration _)

theorem order_target (kind : Kind) (b : Nat) : (target kind b).graph.n=
    if (boundary b).isSome then b+4 else b+5 := by
  unfold target
  cases boundary b <;> cases kind <;> simp [smallTarget,RankedFifteenSubset.target,RankedFifteenSubset.base,
    RankedFifteenSubset.graph,edgeless,output,SubsetDuality.toggleGraph] <;> omega

theorem exact_order_minimum (kind : Kind) (b : Nat) (p : Instance)
    (same : models kind p=amount b) : (target kind b).graph.n≤p.graph.n := by
  have floor := SubsetCountBounds.order_floor kind p b (by omega)
  rw [order_target]
  cases h : boundary b with
  | some _ => exact floor
  | none =>
    change b+5≤p.graph.n
    by_cases exact : p.graph.n=b+4
    · have empty := SubsetCountBounds.thin_boundary kind p b (by omega) exact
      have count := empty_count kind p empty
      rw [same,exact] at count
      exact (no_boundary b h _ count.symm).elim
    · omega

theorem strict_order_minimum (kind : Kind) (b f : Nat) (strict : 1<f) (p : Instance)
    (same : models kind p=amount b*f) : (target kind (b+1)).graph.n≤p.graph.n := by
  have live := Nat.mul_le_mul_left (amount b) (show 2≤f by omega)
  rw [← RankedFifteenFrontier.next_amount,← same] at live
  have floor := SubsetCountBounds.order_floor kind p (b+1) live
  rw [order_target]
  cases h : boundary (b+1) with
  | some _ => exact floor
  | none =>
    change b+1+5≤p.graph.n
    by_cases middle : p.graph.n=b+1+4
    · have fit : models kind p≤2^p.graph.n := CountCubes.count_le _
      rw [same,middle,show b+1+4=b+5 by omega,Nat.pow_add] at fit
      have two : f=2 := by
        by_cases more : 3≤f
        · have enough := Nat.mul_le_mul_left (amount b) more
          have pos := Nat.two_pow_pos b
          unfold amount at enough fit
          omega
        · omega
      rw [two,← RankedFifteenFrontier.next_amount] at same
      have empty := SubsetCountBounds.thin_boundary kind p (b+1) live middle
      have count := empty_count kind p empty
      rw [same,middle] at count
      exact (no_boundary (b+1) h _ count.symm).elim
    · omega

def exact {P : Problem} (kind : Kind) (b : P.Instance → Nat)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    ParsimoniousReduction P (problem kind) :=
  ⟨fun p => target kind (b p),fun p => (source p).trans (code kind (b p))⟩

def strict {P : Problem} (kind : Kind) (b : P.Instance → Nat)
    (source : ∀ p : P.Instance, WitnessEquiv (Solutions P p) (Fin (amount (b p)))) :
    UniformReduction P (problem kind) where
  map p := target kind (b p+1)
  factor _ := 2
  positive _ := by decide
  witnesses p := ((((source p).product (WitnessEquiv.refl (Fin 2))).trans
    (WitnessEquiv.finProduct (amount (b p)) 2 (by decide))).trans
    ((WitnessEquiv.finCast (RankedFifteenFrontier.next_amount (b p)).symm).trans (code kind (b p+1)))).symm

end NPFormal.RankedSubsetOrder
