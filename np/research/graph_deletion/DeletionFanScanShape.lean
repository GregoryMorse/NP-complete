import DeletionFanScan
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionFanScanShape
open TightCoverBudget DeletionFan DeletionFanParser DeletionFanScan
open DeletionFanRaw (rawAdjacent Shape namedEdges)

theorem base_nodup {m : Nat} (raw : Edges m) : (base raw).Nodup := by
  unfold base
  apply List.Pairwise.filter
  apply List.pairwise_flatMap.mpr
  constructor
  · intro i _
    exact (List.nodup_finRange _).map _ (fun j k distinct same => distinct (congrArg Prod.snd same))
  · apply (List.nodup_finRange _).imp
    intro i j distinct a ha b hb same
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact distinct (congrArg Prod.fst same)

theorem group_nodup {m : Nat} (raw : Edges m)
    (e : Fin (coreLabels raw).length × Fin (coreLabels raw).length) : (group raw e).Nodup :=
  (List.nodup_finRange m).filter _

theorem groups_disjoint {m : Nat} (raw : Edges m) (v : Fin m)
    {a b : Fin (coreLabels raw).length × Fin (coreLabels raw).length}
    (ha : v ∈ group raw a) (hb : v ∈ group raw b) : a = b := by
  have same := ((mem_group raw v a).mp ha).2.symm.trans ((mem_group raw v b).mp hb).2
  have pairs : (coreLabels raw).get a.1 = (coreLabels raw).get b.1 ∧
      (coreLabels raw).get a.2 = (coreLabels raw).get b.2 := by simpa using same
  exact Prod.ext (core_injective raw pairs.1) (core_injective raw pairs.2)

theorem core_name {m : Nat} (raw : Edges m) (i : Fin (coreLabels raw).length) :
    coreVertex raw (names raw (.inl i)) = true :=
  (mem_core raw _).mp (List.get_mem _ _)

theorem satellite_name {m : Nat} (raw : Edges m) (s : Satellite (proposedFan raw)) :
    names raw (.inr s) ∈ group raw (edge (proposedFan raw) s.1) := List.get_mem _ _

theorem satellite_outside {m : Nat} (raw : Edges m) (s : Satellite (proposedFan raw)) :
    coreVertex raw (names raw (.inr s)) = false :=
  ((mem_group raw _ _).mp (satellite_name raw s)).1

theorem names_injective {m : Nat} (raw : Edges m) : Function.Injective (names raw) := by
  intro u v same
  cases u with
  | inl i =>
    cases v with
    | inl j => exact congrArg Sum.inl (core_injective raw same)
    | inr t =>
      have hit := core_name raw i
      rw [same,satellite_outside raw t] at hit
      contradiction
  | inr s =>
    cases v with
    | inl j =>
      have hit := satellite_outside raw s
      rw [same,core_name raw j] at hit
      contradiction
    | inr t =>
      rcases s with ⟨e,i⟩
      rcases t with ⟨f,j⟩
      have member := satellite_name raw ⟨e,i⟩
      have other := satellite_name raw ⟨f,j⟩
      rw [← same] at other
      have sameBase := groups_disjoint raw _ member other
      have indices : e = f := Fin.ext ((base_nodup raw).eq_of_getElem_eq e.isLt f.isLt sameBase)
      subst f
      have slots : i = j := Fin.ext ((group_nodup raw _).eq_of_getElem_eq i.isLt j.isLt same)
      subst j
      rfl

theorem names_surjective {m : Nat} (raw : Edges m) (assigned : Assigned raw) :
    Function.Surjective (names raw) := by
  intro v
  cases status : coreVertex raw v
  · obtain ⟨e,inBase,inGroup⟩ := assigned v status
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp inBase
    obtain ⟨j,eq⟩ := List.mem_iff_get.mp inGroup
    exact ⟨.inr ⟨i,j⟩,eq⟩
  · obtain ⟨i,eq⟩ := List.mem_iff_get.mp ((mem_core raw v).mpr status)
    exact ⟨.inl i,eq⟩

theorem spokes {m : Nat} (raw : Edges m) (s : Satellite (proposedFan raw)) (v : Fin m) :
    rawAdjacent raw (names raw (.inr s)) v ↔
      v = names raw (.inl (edge (proposedFan raw) s.1).1) ∨
      v = names raw (.inl (edge (proposedFan raw) s.1).2) := by
  rw [← mem_neighbors]
  have row := ((mem_group raw _ _).mp (satellite_name raw s)).2
  rw [row]
  simp [names]

private theorem core_adjacent {m : Nat} (raw : Edges m) (loopless : ∀ v : Fin m, (v,v) ∉ raw)
    (i j : Fin (coreLabels raw).length) :
    adjacent (proposedFan raw) (.inl i) (.inl j) ↔ rawAdjacent raw (names raw (.inl i)) (names raw (.inl j)) := by
  change ((i,j) ∈ base raw ∨ (j,i) ∈ base raw) ↔ _
  rw [mem_base raw i j,mem_base raw j i]
  constructor
  · exact fun h => h.elim And.right (fun h => h.2.symm)
  · intro hit
    by_cases forward : i < j
    · exact Or.inl ⟨forward,hit⟩
    · by_cases eq : i = j
      · subst j
        exact False.elim (loopless _ (hit.elim id id))
      · have different : i.val ≠ j.val := fun h => eq (Fin.ext h)
        exact Or.inr ⟨by omega,hit.symm⟩

private theorem satellite_adjacent {m : Nat} (raw : Edges m) (s : Satellite (proposedFan raw))
    (i : Fin (coreLabels raw).length) : adjacent (proposedFan raw) (.inr s) (.inl i) ↔
      rawAdjacent raw (names raw (.inr s)) (names raw (.inl i)) := by
  rw [spokes]
  change (i = (edge (proposedFan raw) s.1).1 ∨ i = (edge (proposedFan raw) s.1).2) ↔ _
  simp only [names,(core_injective raw).eq_iff]

theorem adjacency_iff {m : Nat} (raw : Edges m) (loopless : ∀ v : Fin m, (v,v) ∉ raw)
    (a b : Vertex (proposedFan raw)) :
    adjacent (proposedFan raw) a b ↔ rawAdjacent raw (names raw a) (names raw b) := by
  cases a with
  | inl i =>
    cases b with
    | inl j => exact core_adjacent raw loopless i j
    | inr s =>
      have swap : adjacent (proposedFan raw) (.inl i) (.inr s) ↔
          adjacent (proposedFan raw) (.inr s) (.inl i) :=
        ⟨symmetric _ _ _,symmetric _ _ _⟩
      exact swap.trans ((satellite_adjacent raw s i).trans Or.comm)
  | inr s =>
    cases b with
    | inl i => exact satellite_adjacent raw s i
    | inr t =>
      change False ↔ _
      rw [spokes]
      refine ⟨False.elim,?_⟩
      intro hit
      have out := satellite_outside raw t
      rcases hit with h | h <;> rw [h,core_name] at out <;> contradiction

theorem shape_iff {m : Nat} (raw : Edges m) (loopless : ∀ v : Fin m, (v,v) ∉ raw) :
    Shape (proposedFan raw) raw (names raw) ↔ Assigned raw := by
  constructor
  · intro shape v outside
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp (shape.complete v)
    cases u with
    | inl i => rw [core_name raw i] at outside; contradiction
    | inr s => exact ⟨_,List.get_mem (base raw) s.1,satellite_name raw s⟩
  · intro assigned
    let fan := proposedFan raw
    refine ⟨(DeletionFanCutTransport.vertices_nodup fan).map _
      (fun _ _ different same => different (names_injective raw same)), ?_, ?_, ?_⟩
    · intro v
      obtain ⟨u,rfl⟩ := names_surjective raw assigned v
      exact List.mem_map.mpr ⟨u,DeletionFanCutTransport.members fan u,rfl⟩
    · intro e member
      obtain ⟨⟨a,b⟩,found,rfl⟩ := List.mem_map.mp member
      exact (adjacency_iff raw loopless a b).mp ((emitted_adjacency fan a b).mp (Or.inl found))
    · rintro ⟨u,v⟩ member
      obtain ⟨a,rfl⟩ := names_surjective raw assigned u
      obtain ⟨b,rfl⟩ := names_surjective raw assigned v
      have edge := (adjacency_iff raw loopless a b).mpr (Or.inl member)
      rcases (emitted_adjacency fan a b).mpr edge with forward | backward
      · exact Or.inl (List.mem_map.mpr ⟨(a,b),forward,rfl⟩)
      · exact Or.inr (List.mem_map.mpr ⟨(b,a),backward,rfl⟩)

theorem checker_iff_assignment {m : Nat} (raw : Edges m)
    (loopless : ∀ v : Fin m, (v,v) ∉ raw) :
    DeletionFanRaw.checkShape (proposedFan raw) raw (names raw) = true ↔ Assigned raw :=
  DeletionFanRaw.check_shape_iff _ _ _ |>.trans (shape_iff raw loopless)

def assignedCheck {m : Nat} (raw : Edges m) : Bool :=
  (List.finRange m).all fun v => coreVertex raw v ||
    (base raw).any (fun e => decide (v ∈ group raw e))

theorem assigned_check_iff {m : Nat} (raw : Edges m) : assignedCheck raw = true ↔ Assigned raw := by
  unfold assignedCheck
  constructor
  · intro pass v outside
    have hit := List.all_eq_true.mp pass v (List.mem_finRange v)
    simp only [outside,Bool.false_or] at hit
    obtain ⟨e,member,grouped⟩ := List.any_eq_true.mp hit
    exact ⟨e,member,of_decide_eq_true grouped⟩
  · intro assigned
    apply List.all_eq_true.mpr
    intro v _
    cases status : coreVertex raw v
    · obtain ⟨e,member,grouped⟩ := assigned v status
      simp only [Bool.false_or]
      exact List.any_eq_true.mpr ⟨e,member,decide_eq_true grouped⟩
    · rfl

theorem shape_check_agrees {m : Nat} (raw : Edges m) (loopless : ∀ v : Fin m, (v,v) ∉ raw) :
    DeletionFanRaw.checkShape (proposedFan raw) raw (names raw) = assignedCheck raw := by
  have equiv := (checker_iff_assignment raw loopless).trans (assigned_check_iff raw).symm
  cases existing : DeletionFanRaw.checkShape (proposedFan raw) raw (names raw) <;>
    cases scanned : assignedCheck raw <;> simp [existing,scanned] at equiv ⊢

def eligible {m : Nat} (raw : Edges m) (budget : Nat) : Bool :=
  decide (1 ≤ budget) && decide (0 < (base raw).length) &&
    ((coreLabels raw).all fun v => decide ((neighbors raw v).length ≠ 1))

def scanCheck {m : Nat} (raw : Edges m) (budget : Nat) : Bool :=
  eligible raw budget && assignedCheck raw

theorem scan_check_iff {m : Nat} (raw : Edges m) (loopless : ∀ v : Fin m, (v,v) ∉ raw) (budget : Nat) :
    scanCheck raw budget = true ↔ eligible raw budget = true ∧ Shape (proposedFan raw) raw (names raw) := by
  rw [scanCheck, Bool.and_eq_true, assigned_check_iff, shape_iff raw loopless]

end NPFormal.DeletionFanScanShape
