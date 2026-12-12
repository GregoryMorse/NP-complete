import CliqueColex
import NPFormal.FiniteSelections
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CliqueSetBounds
open GraphComplements (edgeCount)
open CliqueDegreeCounts (adjacent adjacent_iff degree support total neighbors)
open VertexSubsets (card clique)
open SubsetCountBounds (models truth truth_iff)

def HasClique (g : SymmetricGraphs.Instance) (k : Nat) : Prop :=
  ∃ w : Fin g.n → Bool, k≤card w ∧ clique g w

theorem neighbor_in_support (g : SymmetricGraphs.Instance) (v u : Fin g.n)
    (seen : u∈neighbors g v) : u∈support g := by
  have ⟨ne,edge⟩ := (adjacent_iff _ _ _).mp (List.mem_filter.mp seen).2
  exact List.mem_filter.mpr ⟨List.mem_finRange _,CliqueSupport.endpoint_live g u v ne.symm
    ((g.symmetric _ _).trans edge)⟩

theorem missing_neighbor (g : SymmetricGraphs.Instance) (v u : Fin g.n)
    (ne : v≠u) (hv : v∈support g) (hu : u∈support g)
    (off : g.adjacent v u=false) : degree g v+2≤(support g).length := by
  have noSelf : v∉neighbors g v := by
    intro self
    exact ((adjacent_iff _ _ _).mp (List.mem_filter.mp self).2).1 rfl
  have noU : u∉neighbors g v := by
    intro seen
    have yes := ((adjacent_iff _ _ _).mp (List.mem_filter.mp seen).2).2
    rw [off] at yes
    cases yes
  have nodup : (u::v::neighbors g v).Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_,List.nodup_cons.mpr ⟨noSelf,(List.nodup_finRange _).filter _⟩⟩
    intro seen
    rcases List.mem_cons.mp seen with eq | other
    · exact ne eq.symm
    · exact noU other
  apply List.Nodup.length_le_of_subset nodup
  intro x seen
  rcases List.mem_cons.mp seen with rfl | other
  · exact hu
  · rcases List.mem_cons.mp other with rfl | member
    · exact hv
    · exact neighbor_in_support g _ _ member

theorem small_degree_or_clique (g : SymmetricGraphs.Instance) (k : Nat)
    (large : 2≤k) (edges : 0<edgeCount g) (fit : 2*edgeCount g<(k-1)*(k+1)) :
    (∃ v : Fin g.n, 0<degree g v ∧ degree g v≤k-2) ∨ HasClique g k := by
  obtain ⟨v,positive,least,_⟩ := CliqueDegreeCounts.min_degree g edges
  by_cases small : degree g v≤k-2
  · exact Or.inl ⟨v,positive,small⟩
  · apply Or.inr
    have minBound : k-1≤degree g v := by omega
    have s := CliqueDegreeCounts.degree_add_one g v ((CliqueDegreeCounts.live_iff_positive g v).mpr positive)
    have sum : degree g v*(support g).length≤2*edgeCount g := by
      rw [← CliqueDegreeCounts.support_mass g,← FiniteRegions.mass_const]
      exact FiniteRegions.mass_le _ _ _ least
    have fewer : (support g).length≤k := by
      by_cases over : k+1≤(support g).length
      · have too := Nat.mul_le_mul minBound over
        omega
      · omega
    refine ⟨CliqueSupport.live g,by change k≤(support g).length; omega,?_⟩
    intro a b different left right
    have aMem : a∈support g := List.mem_filter.mpr ⟨List.mem_finRange _,left⟩
    have bMem : b∈support g := List.mem_filter.mpr ⟨List.mem_finRange _,right⟩
    cases label : g.adjacent a b
    · have impossible := missing_neighbor g a b different aMem bMem label
      have enough := least a aMem
      omega
    · rfl

abbrev onMask {n : Nat} (w : Fin n → Bool) : SymmetricGraphs.Instance where
  n := n
  adjacent a b := w a && w b
  symmetric _ _ := Bool.and_comm _ _

theorem live_mask {n : Nat} (w : Fin n → Bool) (large : 2≤card w) :
    CliqueSupport.live (onMask w)=w := by
  funext u
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro live
    have positive := (CliqueDegreeCounts.live_iff_positive (onMask w) u).mp live
    obtain ⟨v,seen⟩ := List.exists_mem_of_ne_nil _ (List.length_pos_iff.mp positive)
    have together := ((adjacent_iff _ _ _).mp (List.mem_filter.mp seen).2).2
    exact (Bool.and_eq_true_iff.mp together).1
  · intro selected
    obtain ⟨v,ne,pick⟩ := CliqueSupport.other_selected w large u
    exact CliqueSupport.endpoint_live _ _ _ ne (Bool.and_eq_true_iff.mpr ⟨selected,pick⟩)

theorem mask_count {n : Nat} (w : Fin n → Bool) (large : 2≤card w) :
    total (onMask w)=2^card w-card w-1 := by
  let g := onMask w
  let c := CliqueSupport.core g
  have l : CliqueSupport.live g=w := live_mask w large
  have order : c.n=card w := by
    change (SupportCompression.selected (CliqueSupport.live g)).values.length=_
    rw [l,SupportCompression.selected,FiniteModels.filterEnumeration_length]
    rfl
  have complete (a b : Fin c.n) (_ : a≠b) : c.adjacent a b=true := by
    have labels (x : Fin c.n) : w (CliqueSupport.original g x)=true := by
      rw [← l]
      exact ((CliqueSupport.slots g).decode x).property
    exact Bool.and_eq_true_iff.mpr ⟨labels a,labels b⟩
  have compress := CliqueSupport.large_count ⟨g,2⟩ (by change (2 : Int)≤2; decide)
  have count := CliqueColex.complete_count c complete
  rw [order] at count
  exact compress.trans count

theorem contains_lower (g : SymmetricGraphs.Instance) (k : Nat) (large : 2≤k)
    (existsClique : HasClique g k) : 2^k-k-1≤total g := by
  obtain ⟨w,fit,proper⟩ := existsClique
  let x := FiniteSelections.shrink g.n w k
  have same : card x=k := FiniteSelections.shrink_card _ _ _ fit
  have lower := mask_count x (by omega : 2≤card x)
  rw [same] at lower
  rw [← lower]
  apply CountCubes.count_mono
  intro y yes
  have ⟨size,hy⟩ := (truth_iff .clique ⟨onMask x,2⟩ y).mp yes
  apply (truth_iff .clique ⟨g,2⟩ y).mpr
  refine ⟨size,?_⟩
  intro a b ne first second
  have both := Bool.and_eq_true_iff.mp (hy a b ne first second)
  exact proper a b ne (FiniteSelections.shrink_subset _ _ _ _ both.1)
    (FiniteSelections.shrink_subset _ _ _ _ both.2)

theorem detach_preserves_absence (g : SymmetricGraphs.Instance) (v : Fin g.n) (k : Nat)
    (absent : ¬HasClique g k) : ¬HasClique (CliqueDegreeCounts.detach g v) k := by
  rintro ⟨w,fit,proper⟩
  exact absent ⟨w,fit,fun a b ne first second =>
    ((CliqueDegreeCounts.detach_adjacent _ _ _ _).mp (proper a b ne first second)).2.2⟩

end NPFormal.CliqueSetBounds
