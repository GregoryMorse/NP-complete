import DominationTag
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DominationTag
open FiniteGraphCounts ClauseFrontier FiniteRegions
variable {n : Nat}

theorem unique_edges (adj : Fin n → Fin n → Bool) : (edges adj).Nodup := by
  suffices (PermutationMatrix.pairs n).Nodup from this.filter _
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    exact ((List.nodup_finRange n).filter _).map _ (fun b c ne eq => ne (congrArg Prod.snd eq))
  · apply (List.nodup_finRange n).imp
    intro a b different x inA y inB equal
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp inA
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp inB
    exact different (congrArg Prod.fst equal)

theorem one_edge (adj : Fin n → Fin n → Bool) :
    (edges (link adj)).length = (edges adj).length + 1 := by
  let old := (edges adj).map (fun ab => (ab.1.castAdd 2,ab.2.castAdd 2))
  let extra := ((0 : Fin 2).natAdd n,(1 : Fin 2).natAdd n)
  have different : (extra :: old).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,(unique_edges adj).map _ ?_⟩
    · intro bad
      obtain ⟨a,_,eq⟩ := List.mem_map.mp bad
      exact cross a.1 0 (congrArg Prod.fst eq)
    · intro a b ne eq
      apply ne
      exact Prod.ext (Fin.ext (congrArg (fun v : Fin (n+2) × Fin (n+2) => v.1.val) eq))
        (Fin.ext (congrArg (fun v : Fin (n+2) × Fin (n+2) => v.2.val) eq))
  have mem (i j : Fin (n+2)) :
      (i,j) ∈ edges (link adj) ↔ (i,j) ∈ extra :: old := by
    simp only [edges,List.mem_filter,PermutationMatrix.mem_pairs,List.mem_cons,extra,old,
      Prod.mk.injEq,List.mem_map,Prod.exists]
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i <;>
      refine Fin.addCases (fun b => ?_) (fun b => ?_) j <;>
      simp only [link,Fin.addCases_right,Fin.addCases_left]
    · have inj (x y : Fin n) : x.castAdd 2=y.castAdd 2 ↔ x=y := by
        exact ⟨fun h => Fin.ext (congrArg (fun t : Fin (n+2) => t.val) h),fun h => h ▸ rfl⟩
      simp only [cross,inj,false_and,false_or,Fin.val_castAdd]
      constructor
      · exact fun h => ⟨a,b,h,rfl,rfl⟩
      · rintro ⟨u,v,h,rfl,rfl⟩
        exact h
    · simp [cross]
    · simp [cross]
    · have inj (x y : Fin 2) : x.natAdd n=y.natAdd n ↔ x=y := by
        exact ⟨fun h => Fin.ext (Nat.add_left_cancel (show n+x.val=n+y.val from congrArg Fin.val h)),fun h => h ▸ rfl⟩
      simp only [inj,cross,and_false,exists_false,or_false,Fin.val_natAdd]
      simp only [Nat.add_lt_add_iff_left]
      exact (show ∀ x y : Fin 2, x.val<y.val ∧ (x != y)=true ↔ x=0 ∧ y=1 by decide) a b
  have perm := (List.perm_ext_iff_of_nodup (unique_edges (link adj)) different).mpr
    (fun ij => mem ij.1 ij.2)
  simpa only [List.length_cons,old,List.length_map] using perm.length_eq

local instance {k : Nat} : BEq (Literal k) := ⟨fun a b => decide (a=b)⟩
local instance {k : Nat} : LawfulBEq (Literal k) where
  eq_of_beq := of_decide_eq_true
  rfl := decide_eq_true rfl

theorem normalized_edges (p : CNF) :
    (edges (exact.map p).graph.adjacent).length = 5*p.n + ClauseFrontier.occurrences (rows p) := by
  apply (SatDomination.edge_count (output p)).trans
  change 5*p.n+((List.finRange (rows p).length).map
    (fun j => ((rows p).get j).eraseDups.length)).sum=_
  have eq (j : Fin (rows p).length) : ((rows p).get j).eraseDups=(rows p).get j :=
    LocalTupleClauses.stable_dedup _ (clean p _ (List.get_mem _ _))
  simp only [eq]
  have read : (List.finRange (rows p).length).map (rows p).get=rows p := by
    rw [List.finRange,List.map_ofFn]
    exact List.ofFn_getElem
  exact congrArg (5*p.n+·) (congrArg List.sum
    ((List.map_map ..).symm.trans (congrArg (List.map List.length) read)))

theorem profile (p : CNF) :
    (exact.map p).graph.n=4*p.n+(rows p).length ∧
    (strict.map p).graph.n=(exact.map p).graph.n+2 ∧
    (edges (strict.map p).graph.adjacent).length=5*p.n+ClauseFrontier.occurrences (rows p)+1 ∧
    (exact.map p).bound=(p.n : Int) ∧ (strict.map p).bound=(p.n : Int)+1 := by
  exact ⟨congrArg (· + (rows p).length) (Nat.mul_comm p.n 4),rfl,
    (one_edge (exact.map p).graph.adjacent).trans (congrArg (· + 1) (normalized_edges p)),rfl,rfl⟩

/-- An independent single-pick tag with two or more possible witnesses
needs at least two vertices and at least one edge. -/
theorem tag_minimum (adj : Fin n → Fin n → Bool)
    (sym : ∀ i j,adj i j=adj j i) (a b : Fin n) (diff : a≠b)
    (dominates : ∀ i,DominatingCover.closed adj i a=true) :
    2≤n ∧ 1≤(edges adj).length := by
  have ne : a.val≠b.val := fun h => diff (Fin.ext h)
  have wire : adj b a=true := by simpa [DominatingCover.closed,Ne.symm diff] using dominates b
  refine ⟨by omega,List.length_pos_iff_exists_mem.mpr ?_⟩
  by_cases lt : b.val<a.val
  · exact ⟨(b,a),List.mem_filter.mpr ⟨(PermutationMatrix.mem_pairs _ _ _).mpr lt,wire⟩⟩
  · exact ⟨(a,b),List.mem_filter.mpr ⟨(PermutationMatrix.mem_pairs _ _ _).mpr (by omega),
      (sym a b).trans wire⟩⟩

theorem minimum (p : CNF) (ys : Tape p.n) (cost : Smaller (rows p) ys)
    (order : Fin p.n → Nat) (blocks : ∀ i, DominationBlock.Template (order i)) :
    (exact.map p).graph.n ≤ mass (List.finRange p.n) order + ys.length ∧
    (edges (exact.map p).graph.adjacent).length ≤ mass (List.finRange p.n)
      (fun i => (edges (blocks i).adjacent).length) + ClauseFrontier.occurrences ys := by
  have lo := mass_le (List.finRange p.n) (fun _ => 4) order
    (fun i _ => DominationBlock.order_minimum (blocks i))
  have ed := mass_le (List.finRange p.n) (fun _ => 5) (fun i => (edges (blocks i).adjacent).length)
    (fun i _ => DominationBlock.edge_minimum (blocks i))
  simp only [mass_const,List.length_finRange] at lo ed
  exact ⟨Nat.le_trans (Nat.le_of_eq (profile p).1) (Nat.add_le_add lo cost.count),
    Nat.le_trans (Nat.le_of_eq (normalized_edges p)) (Nat.add_le_add ed cost.mass)⟩

end NPFormal.DominationTag
