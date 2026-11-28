import DeletionCycleGraph
import DeletionObstructionOptimum
set_option autoImplicit false
set_option warningAsError true

namespace NPFormal.DeletionCyclePrune
open DeletionCycleSearch DeletionCycleGraph

abbrev Rows (s : Nat) := List (List (Fin s))

def subsumes {s : Nat} (a b : List (Fin s)) : Bool := a.all (fun v => decide (v∈b))

theorem subsumes_iff {s : Nat} (a b : List (Fin s)) : subsumes a b=true ↔ a⊆b := by
  simp only [subsumes,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h _ mem => h _ mem,fun h _ mem => h mem⟩

def retain {s : Nat} (kept : Rows s) (r : List (Fin s)) : Rows s :=
  if kept.any (fun prior => subsumes prior r) then kept else kept++[r]

def pruneInto {s : Nat} (kept : Rows s) : Rows s → Rows s
  | [] => kept
  | r::rest => pruneInto (retain kept r) rest

theorem retain_spec {s : Nat} (kept : Rows s) (r : List (Fin s)) :
    kept⊆retain kept r ∧ retain kept r⊆kept++[r] ∧ ∃ q∈retain kept r,q⊆r := by
  by_cases redundant : kept.any (fun prior => subsumes prior r)=true
  · rw [retain,ite_eq_left redundant]
    obtain ⟨q,mem,sub⟩ := List.any_eq_true.mp redundant
    exact ⟨fun _ h => h,fun _ h => List.mem_append_left _ h,q,mem,(subsumes_iff _ _).mp sub⟩
  · rw [retain,ite_eq_right redundant]
    exact ⟨fun _ h => List.mem_append_left _ h,fun _ h => h,r,
      List.mem_append_right _ (List.mem_singleton.mpr rfl),fun _ h => h⟩

theorem prune_spec {s : Nat} (kept rest : Rows s) :
    (pruneInto kept rest)⊆kept++rest ∧
      ∀ r∈kept++rest,∃ q∈pruneInto kept rest,q⊆r := by
  induction rest generalizing kept with
  | nil => simp only [pruneInto,List.append_nil]
           exact ⟨fun _ h => h,fun r h => ⟨r,h,fun _ same => same⟩⟩
  | cons r more ih =>
    have step := retain_spec kept r
    have tail := ih (retain kept r)
    refine ⟨?_,?_⟩
    · intro q h
      have mem := tail.1 h
      apply List.mem_append.mpr
      rcases List.mem_append.mp mem with early | late
      · rcases List.mem_append.mp (step.2.1 early) with old | head
        · exact Or.inl old
        · exact Or.inr (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp head)))
      · exact Or.inr (List.mem_cons_of_mem _ late)
    · intro q member
      rcases List.mem_append.mp member with old | unprocessed
      · exact tail.2 q (List.mem_append_left _ (step.1 old))
      · rcases List.mem_cons.mp unprocessed with rfl | late
        · obtain ⟨p,present,below⟩ := step.2.2
          obtain ⟨best,chosen,contained⟩ := tail.2 p (List.mem_append_left _ present)
          exact ⟨best,chosen,fun _ h => below (contained h)⟩
        · exact tail.2 q (List.mem_append_right _ late)

theorem reverse_subset {s : Nat} {a b : List (Fin s)} (sub : b⊆a) (simple : b.Nodup)
    (noLonger : a.length≤b.length) : a⊆b := by
  intro i member
  by_cases seen : i∈b
  · exact seen
  · have rest : b⊆a.erase i := by
      intro j hit
      have distinct : j≠i := fun h => seen (h ▸ hit)
      exact (List.mem_erase_of_ne distinct).mpr (sub hit)
    have bound := simple.length_le_of_subset rest
    have shorter := List.length_erase_of_mem member
    have size := List.length_pos_of_mem member
    omega

def Incomparable {s : Nat} (a b : List (Fin s)) : Prop := ¬a⊆b ∧ ¬b⊆a

theorem prune_antichain {s : Nat} (kept rest : Rows s) (apart : kept.Pairwise Incomparable)
    (lengths : (kept++rest).Pairwise (fun a b => a.length≤b.length))
    (simple : ∀ r∈kept++rest,r.Nodup) : (pruneInto kept rest).Pairwise Incomparable := by
  induction rest generalizing kept with
  | nil => exact apart
  | cons r more ih =>
    by_cases redundant : kept.any (fun prior => subsumes prior r)=true
    · rw [pruneInto,retain,ite_eq_left redundant]
      apply ih kept apart
      · obtain ⟨past,next,order⟩ := List.pairwise_append.mp lengths
        apply List.pairwise_append.mpr
        exact ⟨past,next.tail,fun a ha b hb => order a ha b (List.mem_cons_of_mem _ hb)⟩
      · intro row member
        rcases List.mem_append.mp member with past | future
        · exact simple row (List.mem_append_left _ past)
        · exact simple row (List.mem_append_right _ (List.mem_cons_of_mem _ future))
    · rw [pruneInto,retain,ite_eq_right redundant]
      apply ih (kept++[r])
      · apply List.pairwise_append.mpr
        refine ⟨apart,by simp,?_⟩
        intro a used b head
        have same : b=r := List.mem_singleton.mp head
        subst b
        have notBelow : ¬a⊆r := fun below =>
          redundant (List.any_eq_true.mpr ⟨a,used,(subsumes_iff _ _).mpr below⟩)
        refine ⟨notBelow,fun back => ?_⟩
        have len := (List.pairwise_append.mp lengths).2.2 a used r List.mem_cons_self
        exact notBelow (reverse_subset back (simple _ (List.mem_append_right _ List.mem_cons_self)) len)
      · simpa only [List.append_assoc,List.singleton_append] using lengths
      · simpa only [List.append_assoc,List.singleton_append] using simple

theorem pairwise_minimal {s : Nat} {rows : Rows s} (apart : rows.Pairwise Incomparable)
    {a b : List (Fin s)} (ha : a∈rows) (hb : b∈rows) (sub : b⊆a) : b=a := by
  induction apart with
  | nil => cases ha
  | @cons x rest first remaining ih =>
    rcases List.mem_cons.mp ha with rfl | laterA
    · rcases List.mem_cons.mp hb with rfl | laterB
      · rfl
      · exact ((first b laterB).2 sub).elim
    · rcases List.mem_cons.mp hb with rfl | laterB
      · exact ((first a laterA).1 sub).elim
      · exact ih laterA laterB

end NPFormal.DeletionCyclePrune
