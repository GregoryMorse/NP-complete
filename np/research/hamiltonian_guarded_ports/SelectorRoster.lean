import SelectorBijection
import NPFormal.FinitePairCounts

namespace NPFormal.SelectorRoster

open SelectorSource SelectorSourceCycle SelectorSuffix SelectorPathDecode SelectorBijection SelectorGraph
open PermutationMatrix

def neighbors {k : Nat} (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) :
    List (Fin k) :=
  (List.finRange k).filter (fun u => undirectedArc edges anchor (expand anchor u))

theorem neighbor_mem {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (u : Fin k) :
    u ∈ neighbors anchor edges ↔
      (anchor,expand anchor u) ∈ edges ∨ (expand anchor u,anchor) ∈ edges := by
  simp [neighbors,undirectedArc]

theorem expand_lt {k : Nat} (anchor : Fin (k+1)) {u v : Fin k} (inOrder : u.val<v.val) :
    (expand anchor u).val < (expand anchor v).val := by
  change (if u.val<anchor.val then u.val else u.val+1) <
    (if v.val<anchor.val then v.val else v.val+1)
  split <;> split <;> omega

private theorem expand_inj {k : Nat} (anchor : Fin (k+1)) :
    Function.Injective (expand anchor) := by
  intro u v same
  have values := congrArg Fin.val same
  apply Fin.ext
  rcases Nat.lt_trichotomy u.val v.val with before | equal | after
  · have forced := expand_lt anchor before
    omega
  · exact equal
  · have forced := expand_lt anchor after
    omega

private def incidentEdge {k : Nat} (anchor : Fin (k+1)) (u : Fin k) : Fin (k+1) × Fin (k+1) :=
  if (expand anchor u).val<anchor.val then (expand anchor u,anchor) else (anchor,expand anchor u)

private theorem incidentEdge_inj {k : Nat} (anchor : Fin (k+1)) :
    Function.Injective (incidentEdge anchor) := by
  intro u v equality
  by_cases first : (expand anchor u).val<anchor.val <;> by_cases second : (expand anchor v).val<anchor.val
  · exact expand_inj anchor (by simpa [incidentEdge,first,second] using congrArg Prod.fst equality)
  · exact (expand_away anchor u (by simpa [incidentEdge,first,second] using congrArg Prod.fst equality)).elim
  · exact (expand_away anchor v (by simpa [incidentEdge,first,second] using (congrArg Prod.fst equality).symm)).elim
  · exact expand_inj anchor (by simpa [incidentEdge,first,second] using congrArg Prod.snd equality)

theorem neighbors_size {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (unique : edges.Nodup)
    (ordered : ∀ e ∈ edges, e.1.val<e.2.val) :
    (neighbors anchor edges).length=incidentCount anchor edges := by
  let row := neighbors anchor edges
  let coded := row.map (incidentEdge anchor)
  let incident := edges.filter (fun e => decide (e.1=anchor ∨ e.2=anchor))
  have codedUnique : coded.Nodup := ((List.nodup_finRange k).filter _).map _
    (fun _ _ different same => different (incidentEdge_inj anchor same))
  have incidentUnique : incident.Nodup := unique.filter _
  have into (e : Fin (k+1) × Fin (k+1)) (mem : e ∈ coded) : e ∈ incident := by
    obtain ⟨u,kept,rfl⟩ := List.mem_map.mp mem
    have active := (neighbor_mem anchor edges u).mp kept
    apply List.mem_filter.mpr
    constructor
    · by_cases before : (expand anchor u).val<anchor.val
      · rw [incidentEdge,ite_eq_left before]
        exact active.resolve_left (fun bad => by
          have order := ordered _ bad
          exact Nat.lt_asymm before order)
      · rw [incidentEdge,ite_eq_right before]
        exact active.resolve_right (fun bad => before (ordered _ bad))
    · unfold incidentEdge
      split <;> simp
  have onto (e : Fin (k+1) × Fin (k+1)) (mem : e ∈ incident) : e ∈ coded := by
    obtain ⟨a,b⟩ := e
    obtain ⟨inEdges,atAnchor⟩ := List.mem_filter.mp mem
    have order := ordered (a,b) inEdges
    change a.val < b.val at order
    have incidentTo : a=anchor ∨ b=anchor := of_decide_eq_true atAnchor
    rcases incidentTo with rfl | rfl
    · have off : b ≠ a := by intro same; rw [same] at order; omega
      let u := pack a b off
      have value : expand a u=b := expand_pack _ _ _
      have after : ¬ (expand a u).val<a.val := by rw [value]; omega
      refine List.mem_map.mpr ⟨u,(neighbor_mem a edges u).mpr (Or.inl (by rwa [value])),?_⟩
      rw [incidentEdge,ite_eq_right after,value]
    · have off : a ≠ b := by intro same; rw [same] at order; omega
      let u := pack b a off
      have value : expand b u=a := expand_pack _ _ _
      have before : (expand b u).val<b.val := by rwa [value]
      refine List.mem_map.mpr ⟨u,(neighbor_mem b edges u).mpr (Or.inr (by rwa [value])),?_⟩
      rw [incidentEdge,ite_eq_left before,value]
  have low := codedUnique.length_le_of_subset into
  have high := incidentUnique.length_le_of_subset onto
  simpa only [coded,List.length_map,row,incident,incidentCount] using Nat.le_antisymm low high


abbrev neighborAt {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (j : Fin (neighbors anchor edges).length) : Fin k :=
  (neighbors anchor edges).get j

private theorem neighborAt_inj {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) : Function.Injective (neighborAt anchor edges) := by
  intro i j same
  have unique : (neighbors anchor edges).Nodup := (List.nodup_finRange k).filter _
  exact Fin.ext ((unique.getElem_inj).mp same)

private theorem neighborAt_ordered {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (i j : Fin (neighbors anchor edges).length)
    (earlier : i.val<j.val) :
    (expand anchor (neighborAt anchor edges i)).val < (expand anchor (neighborAt anchor edges j)).val := by
  have ordinal : (List.finRange k).Pairwise (fun i j => i.val<j.val) := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj order
    simpa using order
  have compressed : (neighbors anchor edges).Pairwise (fun i j => i.val<j.val) :=
    ordinal.filter _
  exact expand_lt anchor ((List.pairwise_iff_getElem.mp compressed) i.val j.val i.isLt j.isLt earlier)

private theorem neighborAt_active {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (i : Fin (neighbors anchor edges).length) :
    undirectedArc edges anchor (expand anchor (neighborAt anchor edges i)) = true := by
  have mem : neighborAt anchor edges i ∈ neighbors anchor edges :=
    List.mem_iff_getElem.mpr ⟨i.val,i.isLt,rfl⟩
  exact (List.mem_filter.mp mem).2

private theorem neighborAt_covers {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (u : Fin k)
    (active : undirectedArc edges anchor (expand anchor u)=true) :
    ∃ i, neighborAt anchor edges i=u := by
  have mem : u ∈ neighbors anchor edges := List.mem_filter.mpr ⟨List.mem_finRange u,active⟩
  obtain ⟨j,bound,identified⟩ := List.mem_iff_getElem.mp mem
  exact ⟨⟨j,bound⟩,identified⟩

private theorem rank_pairs_nodup (d : Nat) : (pairs d).Nodup := by
  unfold pairs
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact ((List.nodup_finRange d).filter _).map _
      (fun _ _ apart same => apart (congrArg Prod.snd same))
  · apply (List.nodup_finRange d).imp
    intro a b apart x hx y hy same
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact apart (congrArg Prod.fst same)

/-- Enumerate exactly the increasing pairs of neighbors at the supplied anchor. -/
def pairTable {k : Nat} (anchor : Fin (k+1)) (edges : List (Fin (k+1) × Fin (k+1))) :
    List (Fin k × Fin k) :=
  (pairs (neighbors anchor edges).length).map
    (fun ij => (neighborAt anchor edges ij.1,neighborAt anchor edges ij.2))

theorem pairTable_nodup {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) : (pairTable anchor edges).Nodup :=
  (rank_pairs_nodup _).map _ (fun _ _ apart same => apart (Prod.ext
    (neighborAt_inj anchor edges (congrArg Prod.fst same))
    (neighborAt_inj anchor edges (congrArg Prod.snd same))))

theorem pairTable_mem {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (pair : Fin k × Fin k) :
    pair ∈ pairTable anchor edges ↔ ValidPair edges anchor pair := by
  constructor
  · intro mem
    obtain ⟨⟨i,j⟩,order,rfl⟩ := List.mem_map.mp mem
    exact ⟨neighborAt_active anchor edges i,
      by simpa [undirectedArc,or_comm] using neighborAt_active anchor edges j,
      neighborAt_ordered anchor edges i j ((mem_pairs _ i j).mp order)⟩
  · intro valid
    obtain ⟨u,v⟩ := pair
    obtain ⟨i,atU⟩ := neighborAt_covers anchor edges u valid.1
    obtain ⟨j,atV⟩ := neighborAt_covers anchor edges v
      (by simpa [undirectedArc,or_comm] using valid.2.1)
    have earlier : i.val<j.val := by
      rcases Nat.lt_trichotomy i.val j.val with before | same | after
      · exact before
      · have endpoints : u=v := atU.symm.trans ((congrArg (neighborAt anchor edges) (Fin.ext same)).trans atV)
        exact ((Nat.ne_of_lt valid.2.2) (congrArg (fun x => (expand anchor x).val) endpoints)).elim
      · have back := neighborAt_ordered anchor edges j i after
        rw [atU,atV] at back
        exact (Nat.lt_asymm valid.2.2 back).elim
    exact List.mem_map.mpr ⟨(i,j),(mem_pairs _ i j).mpr earlier,Prod.ext atU atV⟩

theorem pairTable_size {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (unique : edges.Nodup)
    (ordered : ∀ e ∈ edges, e.1.val<e.2.val) :
    (pairTable anchor edges).length =
      incidentCount anchor edges*(incidentCount anchor edges-1)/2 := by
  simp only [pairTable,List.length_map,FinitePairCounts.pairs_length,neighbors_size anchor edges unique ordered]

def pairAt {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (i : Fin (pairTable anchor edges).length) : Fin k × Fin k :=
  (pairTable anchor edges).get i

theorem pairAt_injective {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) : Function.Injective (pairAt anchor edges) :=
  fun _ _ same => Fin.ext (((pairTable_nodup anchor edges).getElem_inj).mp same)

theorem pairAt_valid {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (i : Fin (pairTable anchor edges).length) :
    ValidPair edges anchor (pairAt anchor edges i) :=
  (pairTable_mem anchor edges _).mp (List.mem_iff_getElem.mpr ⟨i.val,i.isLt,rfl⟩)

theorem pairAt_covers {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (pair : Fin k × Fin k)
    (valid : ValidPair edges anchor pair) : ∃ i, pairAt anchor edges i=pair := by
  obtain ⟨i,bound,correct⟩ := List.mem_iff_getElem.mp ((pairTable_mem anchor edges pair).mpr valid)
  exact ⟨⟨i,bound⟩,correct⟩

def emitFromSource {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) :
    List (Fin (TargetOrder (pairTable anchor edges).length k) ×
      Fin (TargetOrder (pairTable anchor edges).length k)) :=
  emit (pairAt anchor edges) (exteriorArcs anchor edges)

theorem emitFromSource_size {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (unique : edges.Nodup)
    (ordered : ∀ e ∈ edges, e.1.val<e.2.val) :
    let d := incidentCount anchor edges
    (emitFromSource anchor edges).length=2*(edges.length-d)+24*(d*(d-1)/2) := by
  simp only [emitFromSource,emitted_arc_count,pairTable_size anchor edges unique ordered]

noncomputable def rosterWitnesses {k : Nat} (anchor : Fin (k+1))
    (edges : List (Fin (k+1) × Fin (k+1))) (room : 2 ≤ k) :
    WitnessEquiv (AnchoredCycle edges anchor room)
      (RootedTarget (pairAt anchor edges) (exteriorArcs anchor edges) (by unfold TargetOrder; omega)) :=
  cycleWitnesses (pairAt anchor edges) anchor edges room _
    (pairAt_valid anchor edges) (pairAt_covers anchor edges) (pairAt_injective anchor edges)

end NPFormal.SelectorRoster
