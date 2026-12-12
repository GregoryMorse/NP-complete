import DeletionFanScanInventory
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanScanOrder
open TightCoverBudget (Edges)
open DeletionFanParser (base coreLabels coreVertex group names)
open DeletionFanScan (core_order core_injective mem_core mem_base group_iff_spokes)
open DeletionFanRaw (rawAdjacent)

/-- Strict tuple order on the normalized undirected edge tape. -/
def Lex {m : Nat} (a b : Fin m × Fin m) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2 < b.2)

theorem lex_asymm {m : Nat} {a b : Fin m × Fin m} (ab : Lex a b) (ba : Lex b a) : False := by
  rcases ab with first | ⟨eq,next⟩ <;> rcases ba with other | ⟨op,last⟩ <;> omega

theorem lex_distinct {m : Nat} {a b : Fin m × Fin m} (ordered : Lex a b) : a ≠ b := by
  intro eq
  subst b
  exact lex_asymm ordered ordered

/-- The production base keeps the raw edge order while discarding any edge
    whose endpoints are not both in the core. -/
def observedBase {m : Nat} (raw : Edges m) : Edges m :=
  raw.filter fun (a,b) => coreVertex raw a && coreVertex raw b

def coreEnds {m : Nat} (raw : Edges m)
    (e : Fin (coreLabels raw).length × Fin (coreLabels raw).length) : Fin m × Fin m :=
  ((coreLabels raw).get e.1,(coreLabels raw).get e.2)

theorem base_sorted {m : Nat} (raw : Edges m) : (base raw).Pairwise Lex := by
  unfold base
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact List.pairwise_map.mpr ((List.pairwise_lt_finRange _).imp (fun h => Or.inr ⟨rfl,h⟩))
  · apply (List.pairwise_lt_finRange _).imp
    intro i j lt a ha b hb
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb
    exact Or.inl lt

theorem core_ends_sorted {m : Nat} (raw : Edges m) : ((base raw).map (coreEnds raw)).Pairwise Lex := by
  apply List.pairwise_map.mpr
  apply (base_sorted raw).imp
  intro a b before
  rcases before with first | ⟨eq,second⟩
  · exact Or.inl ((core_order raw a.1 b.1).mpr first)
  · exact Or.inr ⟨congrArg (coreLabels raw).get eq,(core_order raw a.2 b.2).mpr second⟩

theorem observed_base_members {m : Nat} (raw : Edges m) (ordered : ∀ e ∈ raw, e.1 < e.2)
    (e : Fin m × Fin m) : e ∈ (base raw).map (coreEnds raw) ↔ e ∈ observedBase raw := by
  constructor
  · intro hit
    obtain ⟨⟨i,j⟩,member,rfl⟩ := List.mem_map.mp hit
    obtain ⟨lt,adjacent⟩ := (mem_base raw i j).mp member
    have order : (coreEnds raw (i,j)).1 < (coreEnds raw (i,j)).2 := (core_order raw i j).mpr lt
    have preserved : coreEnds raw (i,j) ∈ raw := by
      have h := (DeletionFanScanInventory.normalized_member raw ordered (coreEnds raw (i,j))).mpr adjacent
      simpa only [DeletionFanScanInventory.normalizeEdge,ite_eq_left order] using h
    exact List.mem_filter.mpr ⟨preserved,(Bool.and_eq_true _ _).mpr
      ⟨(mem_core raw _).mp (List.get_mem _ _),(mem_core raw _).mp (List.get_mem _ _)⟩⟩
  · intro hit
    obtain ⟨member,used⟩ := List.mem_filter.mp hit
    obtain ⟨first,last⟩ := (Bool.and_eq_true _ _).mp used
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_core raw _).mpr first)
    obtain ⟨j,hj⟩ := List.mem_iff_get.mp ((mem_core raw _).mpr last)
    have lt : i < j := (core_order raw i j).mp (by simpa only [hi,hj] using ordered e member)
    have same : coreEnds raw (i,j) = e := Prod.ext hi hj
    have adjacent : rawAdjacent raw (coreEnds raw (i,j)).1 (coreEnds raw (i,j)).2 := by
      rw [same]
      exact Or.inl member
    exact List.mem_map.mpr ⟨(i,j),(mem_base raw i j).mpr ⟨lt,adjacent⟩,same⟩

theorem observed_base_eq {m : Nat} (raw : Edges m)
    (ordered : ∀ e ∈ raw, e.1 < e.2) (sorted : raw.Pairwise Lex) :
    observedBase raw = (base raw).map (coreEnds raw) := by
  have seen : (observedBase raw).Pairwise Lex := sorted.filter _
  have computed := core_ends_sorted raw
  have same := (List.perm_ext_iff_of_nodup (computed.imp lex_distinct) (seen.imp lex_distinct)).mpr
    (observed_base_members raw ordered)
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ x y => False.elim (lex_asymm x y)) seen computed same.symm

theorem core_rank {m : Nat} (raw : Edges m) (i : Fin (coreLabels raw).length) :
    (coreLabels raw).idxOf ((coreLabels raw).get i) = i.val := by
  have fits := List.idxOf_lt_length_of_mem (List.get_mem (coreLabels raw) i)
  let j : Fin (coreLabels raw).length := ⟨_,fits⟩
  have atRank : (coreLabels raw).get j = (coreLabels raw).get i := List.getElem_idxOf fits
  exact congrArg Fin.val (core_injective raw atRank)

/-- Each bucket lists the unused vertices with spokes to these two
    endpoints. The graph scan visits the vertices in ascending label order. -/
def observedGroup {m : Nat} (raw : Edges m) (e : Fin m × Fin m) : List (Fin m) :=
  (List.finRange m).filter fun v => (!coreVertex raw v) &&
    decide (rawAdjacent raw v e.1 ∧ rawAdjacent raw v e.2)

theorem observed_group_eq {m : Nat} (raw : Edges m)
    (e : Fin (coreLabels raw).length × Fin (coreLabels raw).length) (member : e ∈ base raw) :
    observedGroup raw (coreEnds raw e) = group raw e := by
  rcases e with ⟨i,j⟩
  have lt := ((mem_base raw i j).mp member).1
  have seen : (observedGroup raw (coreEnds raw (i,j))).Pairwise (· < ·) :=
    (List.pairwise_lt_finRange _).filter _
  have computed : (group raw (i,j)).Pairwise (· < ·) := (List.pairwise_lt_finRange _).filter _
  have same : ∀ v, v ∈ observedGroup raw (coreEnds raw (i,j)) ↔ v ∈ group raw (i,j) := by
    intro v
    rw [group_iff_spokes raw v i j lt]
    constructor
    · intro present
      obtain ⟨out,spokes⟩ := (Bool.and_eq_true _ _).mp (List.mem_filter.mp present).2
      exact ⟨by simpa using out,of_decide_eq_true spokes⟩
    · rintro ⟨out,spokes⟩
      exact List.mem_filter.mpr ⟨List.mem_finRange _,(Bool.and_eq_true _ _).mpr
        ⟨by simp [out],decide_eq_true spokes⟩⟩
  have perm := (List.perm_ext_iff_of_nodup (seen.imp (fun h eq => by rw [eq] at h; omega))
    (computed.imp (fun h eq => by rw [eq] at h; omega))).mpr same
  exact List.Perm.eq_of_pairwise (fun _ _ _ _ x y => by omega) seen computed perm

def observedBundles {m : Nat} (raw : Edges m) : List ((Nat × Nat) × Nat) :=
  (observedBase raw).map fun e =>
    (((coreLabels raw).idxOf e.1,(coreLabels raw).idxOf e.2),(observedGroup raw e).length)

theorem observed_bundles_eq {m : Nat} (raw : Edges m)
    (ordered : ∀ e ∈ raw, e.1 < e.2) (sorted : raw.Pairwise Lex) :
    observedBundles raw = (base raw).map (fun e => ((e.1.val,e.2.val),(group raw e).length)) := by
  rw [observedBundles,observed_base_eq raw ordered sorted,List.map_map]
  apply List.map_congr_left
  intro e member
  change (((coreLabels raw).idxOf (coreEnds raw e).1,(coreLabels raw).idxOf (coreEnds raw e).2),
    (observedGroup raw (coreEnds raw e)).length) = ((e.1.val,e.2.val),(group raw e).length)
  rw [observed_group_eq raw e member]
  change (((coreLabels raw).idxOf ((coreLabels raw).get e.1),
    (coreLabels raw).idxOf ((coreLabels raw).get e.2)),(group raw e).length) =
      ((e.1.val,e.2.val),(group raw e).length)
  rw [core_rank raw e.1,core_rank raw e.2]

end NPFormal.DeletionFanScanOrder
