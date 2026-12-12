import WidthGraphs
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.WitnessWidth
open GraphComplements SubsetDuality VertexSubsets

private theorem keepAll {A : Type} (xs : List A) :
    (xs.filter (fun _ => true)).length=xs.length :=
  List.length_filter_eq_length_iff.mpr (fun _ _ => rfl)

/-- At capacity even the adjacency table off the diagonal is forced.
The proof reads arbitrary target solutions, without using the converter. -/
theorem shape (kind : Kind) (p : Instance)
    (many : 2^p.graph.n ≤ (subsets kind).count p) :
    (∀ u v,u≠v → p.graph.adjacent u v=isClique kind) ∧
    (if isCover kind then (p.graph.n : Int)≤p.bound else p.bound≤0) := by
  have full : ∀ w,valid kind p w :=
    ((subsets kind).full_iff p).mp (Nat.le_antisymm ((subsets kind).capacity p) many)
  have empty : card (fun _ : Fin p.graph.n => false)=0 := by
    simp [card,FiniteRegions.card]
  have all : card (fun _ : Fin p.graph.n => true)=p.graph.n := by
    simp [card,FiniteRegions.card,keepAll]
  cases kind with
  | independent =>
    refine ⟨fun u v ne => ?_,?_⟩
    · exact Bool.eq_false_iff.mpr (fun e => (full (fun _ => true)).2 u v ne e ⟨rfl,rfl⟩)
    · have h := (full (fun _ => false)).1
      rw [empty,Int.natCast_zero] at h
      exact h
  | cover =>
    refine ⟨fun u v ne => ?_,?_⟩
    · exact Bool.eq_false_iff.mpr (fun e => by
        rcases (full (fun _ => false)).2 u v ne e with z|z <;> cases z)
    · have h := (full (fun _ => true)).1
      rw [all] at h
      exact h
  | clique =>
    refine ⟨fun u v ne => (full (fun _ => true)).2 u v ne rfl rfl,?_⟩
    have h := (full (fun _ => false)).1
    rw [empty,Int.natCast_zero] at h
    exact h

def threshold (k : Kind) (n : Nat) : Int := if isCover k then n else 0
def edgesAt (k : Kind) (n : Nat) := if isClique k then n*(n-1)/2 else 0

theorem rigid (k : Kind) (p : Instance) (many : 2^p.graph.n ≤ (subsets k).count p) :
    edgeCount p.graph=edgesAt k p.graph.n ∧
    SignedWidths.width (threshold k p.graph.n)≤SignedWidths.width p.bound := by
  obtain ⟨adj,limit⟩ := shape k p many
  constructor
  · have eq : FiniteGraphCounts.edges p.graph.adjacent =
        (PermutationMatrix.pairs p.graph.n).filter (fun _ => isClique k) := by
      apply List.filter_congr
      intro r mem
      have lt := (PermutationMatrix.mem_pairs _ r.1 r.2).mp mem
      exact adj _ _ (fun h => Nat.lt_irrefl _ (show r.1.val<r.1.val by rwa [← h] at lt))
    unfold edgeCount edgesAt
    rw [eq]
    cases isClique k
    · simp
    · exact (keepAll _).trans (FinitePairCounts.pairs_length _)
  · unfold threshold
    split
    · rename_i yes
      rw [ite_eq_left yes] at limit
      apply SignedWidths.minimum _ _ (SignedWidths.positive _)
      have fit := SignedWidths.fits_width p.bound
      unfold SignedWidths.fits at fit ⊢
      omega
    · exact SignedWidths.positive _

def hard (k : Kind) (n : Nat) := output .independent k (freeGraph n)

theorem hard_count (k : Kind) (n : Nat) : (subsets k).count (hard k n)=2^n := by
  have base : (subsets .independent).count (freeGraph n)=2^n :=
    ((subsets .independent).full_iff _).mpr
      (fun _ => ⟨Int.natCast_nonneg _,fun _ _ _ edge => Bool.noConfusion edge⟩)
  exact ((dual .independent k).counts (freeGraph n)).trans (by rw [base,Nat.pow_zero,Nat.mul_one])

/-- An equal-order competitor at the full-capacity input cannot improve
the edge count, signed threshold width or vertex identifier width either. -/
theorem tie (k l : Kind) (n : Nat) (p : Instance)
    (many : (subsets k).count (hard k n)≤(subsets l).count p) :
    let actual := output k l (hard k n)
    actual.graph.n≤p.graph.n ∧ (actual.graph.n=p.graph.n →
      edgeCount actual.graph=edgeCount p.graph ∧
      SignedWidths.width actual.bound≤SignedWidths.width p.bound ∧
      BinaryWidths.width (actual.graph.n-1)=BinaryWidths.width (p.graph.n-1)) := by
  rw [hard_count] at many
  let actual := output k l (hard k n)
  have full : 2^actual.graph.n ≤ (subsets l).count actual := by
    have num := (dual k l).counts (hard k n)
    rw [hard_count,Nat.pow_zero,Nat.mul_one] at num
    exact Nat.le_of_eq num.symm
  have bound : actual.bound=threshold l n := by
    cases k <;> cases l <;>
      simp [actual,hard,freeGraph,output,setFlip,isCover,threshold,toggleGraph]
  refine ⟨floor (t:=subsets l) (j:=p) many,fun same => ?_⟩
  have ord : n=p.graph.n := same
  rw [ord] at many
  have alt := rigid l p many
  have a : edgeCount actual.graph=edgesAt l n := (rigid l actual full).1
  refine ⟨a.trans ((congrArg (edgesAt l) ord).trans alt.1.symm),?_,?_⟩
  · change SignedWidths.width actual.bound≤_
    rw [bound,ord]
    exact alt.2
  · rw [same]

end NPFormal.WitnessWidth
