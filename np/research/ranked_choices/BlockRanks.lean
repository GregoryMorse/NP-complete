import NPFormal.GraphSubset.BlockTransversals
import LaminarRank
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.BlockRanks
open LaminarSupports LaminarGreedy

def column {n s : Nat} (owner : Fin n → Fin s) (i : Fin s) : Support n :=
  fun v => decide (owner v=i)

def columns {n s : Nat} (owner : Fin n → Fin s) : List (Support n) :=
  (List.finRange s).map (column owner)

theorem live {n s : Nat} (owner : Fin n → Fin s) (full : ∀ i, ∃ v,owner v=i) :
    Live (columns owner) := by
  intro c member
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
  obtain ⟨v,h⟩ := full i
  exact ⟨v,decide_eq_true h⟩

theorem below_index {n s : Nat} (owner : Fin n → Fin s) (full : ∀ i,∃ v,owner v=i)
    {i j : Fin s} (sub : below (column owner i) (column owner j)) : i=j := by
  obtain ⟨v,hit⟩ := full i
  exact hit.symm.trans (of_decide_eq_true (sub v (decide_eq_true hit)))

theorem apart {n s : Nat} (owner : Fin n → Fin s) {i j : Fin s} (different : i≠j) :
    disjoint (column owner i) (column owner j) := by
  intro v hit
  exact decide_eq_false (fun other => different ((of_decide_eq_true hit).symm.trans other))

theorem laminar {n s : Nat} (owner : Fin n → Fin s) : Laminar (columns owner) := by
  intro a ha b hb
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  by_cases same : i=j
  · subst j
    exact Or.inl (fun _ v => v)
  · exact Or.inr (Or.inr (apart owner same))

theorem certificate {n s : Nat} (owner : Fin n → Fin s) (full : ∀ i,∃ v,owner v=i) :
    Certificate (columns owner) (columns owner) := by
  refine ⟨fun _ h => h, ?_, ?_, ?_⟩
  · exact (List.nodup_finRange s).map _ (fun i j ne eq =>
      ne (below_index owner full (fun v yes => (congrFun eq v) ▸ yes)))
  · intro a ha b hb separate
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
    exact apart owner (fun eq => separate (congrArg (column owner) eq))
  · intro c member
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp member
    refine ⟨column owner j,member,fun _ x => x,?_⟩
    intro a chosen bound
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp chosen
    exact congrArg (column owner) (below_index owner full bound)

theorem onePerBlock {n s : Nat} (owner : Fin n → Fin s) (w : Fin n → Bool) :
    LaminarSupports.holds (columns owner) w ↔
      s≤VertexSubsets.card w ∧ BlockTransversals.unique owner w := by
  constructor
  · intro each
    let rule (i : Fin s) := each (column owner i)
      (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩)
    let get (i : Fin s) :=
      PermutationMatrix.select (finEnumeration n) (selected (column owner i) w) (rule i).1
    let pick : BlockTransversals.Section owner := ⟨fun i => (get i).val,fun i =>
      of_decide_eq_true ((selected_iff _ _ _).mp (get i).property).1⟩
    have same : BlockTransversals.mark owner pick=w := by
      funext v
      apply Bool.eq_iff_iff.mpr
      constructor
      · intro hit
        have eq : v=pick.val (owner v) := eq_of_beq hit
        rw [eq]
        exact ((selected_iff _ _ _).mp (get (owner v)).property).2
      · intro on
        have here : selected (column owner (owner v)) w v=true :=
          (selected_iff _ _ _).mpr ⟨decide_eq_true rfl,on⟩
        exact beq_iff_eq.mpr ((rule (owner v)).2 v _ here (get (owner v)).property)
    exact same ▸ (BlockTransversals.encode owner pick).property
  · intro good c member
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp member
    obtain ⟨v,selectedV,ownerV⟩ := BlockTransversals.filled owner ⟨w,good⟩ i
    refine ⟨⟨v,(selected_iff _ _ _).mpr ⟨decide_eq_true ownerV,selectedV⟩⟩,?_⟩
    intro x y first second
    have hx := (selected_iff _ _ _).mp first
    have hy := (selected_iff _ _ _).mp second
    exact good.2 x y hx.2 hy.2 ((of_decide_eq_true hx.1).trans (of_decide_eq_true hy.1).symm)

def count {n s : Nat} (owner : Fin n → Fin s) : Nat :=
  LaminarRank.sourceCount (columns owner) (columns owner)

private theorem size_filter {n : Nat} (p : Support n) :
    SupportCompression.size p=((List.finRange n).filter p).length := by
  change (FiniteModels.filterEnumeration (finEnumeration n) p).values.length=_
  exact FiniteModels.filterEnumeration_length (finEnumeration n) p

theorem count_product {n s : Nat} (owner : Fin n → Fin s) :
    count owner=((List.finRange s).map (fun i => ((List.finRange n).filter (column owner i)).length)).prod := by
  have nofree : LaminarSlots.freeB (columns owner)=(fun _ => false) := by
    funext v
    have used := (LaminarSlots.used_iff (columns owner) v).mpr
      ⟨column owner (owner v),List.mem_map.mpr ⟨owner v,List.mem_finRange _,rfl⟩,decide_eq_true rfl⟩
    simp [LaminarSlots.freeB,used]
  unfold count LaminarRank.sourceCount LaminarRank.freeWidth LaminarRank.blockWidths
  rw [nofree,size_filter]
  have empty : ((List.finRange n).filter (fun _ => false))=[] := by
    induction (List.finRange n) <;> simp [*]
  simp [columns,List.map_map,Function.comp_def,size_filter,empty]

def rank {n s : Nat} (owner : Fin n → Fin s) (full : ∀ i,∃ v,owner v=i) :
    WitnessEquiv (BlockTransversals.selections owner) (Fin (count owner)) :=
  ((WitnessEquiv.refl (Fin n → Bool)).restrict _ _ (fun w => (onePerBlock owner w).symm)).trans
    (LaminarRank.sourceRank (certificate owner full) (live owner full) (laminar owner))

end NPFormal.BlockRanks
