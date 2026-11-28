import DeletionCycleMasks
import DeletionDirectedInit
import DeletionCliqueBudget
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DeletionCycleIncidence
open DeletionCycleSearch DeletionCycleGraph DeletionWalkWords DeletionSimpleCycle
open DeletionBidirectedView (Walk)

theorem adjacency_mem {n : Nat} (kind : Kind) (es : Edges n) (a b : Fin n) (j : Fin es.length) :
    (b,j)∈adjacency kind es a ↔ es.get j=(a,b) ∨ (directed kind=false ∧ es.get j=(b,a)) := by
  constructor
  · intro found
    obtain ⟨i,_,entry⟩ := List.mem_filterMap.mp found
    unfold neighbor at entry
    dsimp only at entry
    split at entry
    · rename_i front
      have same := Option.some.inj entry
      have index : i=j := congrArg Prod.snd same
      subst i
      exact Or.inl (Prod.ext front (congrArg Prod.fst same))
    · split at entry
      · rename_i backwards
        have same := Option.some.inj entry
        have index : i=j := congrArg Prod.snd same
        subst i
        have endpoint : (es.get j).1=b := congrArg Prod.fst same
        exact Or.inr ⟨backwards.1,Prod.ext endpoint backwards.2⟩
      · contradiction
  · intro edge
    apply List.mem_filterMap.mpr
    refine ⟨j,List.mem_finRange j,?_⟩
    unfold neighbor
    dsimp only
    rcases edge with source | ⟨undirected,rev⟩
    · rw [source]
      simp
    · by_cases same : b=a
      · subst b
        rw [rev]
        simp
      · rw [rev]
        simp [same,undirected]

theorem no_loops {n : Nat} (kind : Kind) (es : Edges n)
    (distinct : ∀ a : Fin n,(a,a)∉es) : Loopless (adjacency kind es) := by
  intro a hop present back
  obtain ⟨b,j⟩ := hop
  change b=a at back
  subst b
  have eq : es.get j=(a,a) := ((adjacency_mem kind es a a j).mp present).elim id And.right
  exact distinct a (List.mem_iff_get.mpr ⟨j,eq⟩)

theorem loop_test {n : Nat} (es : Edges n)
    (passed : es.all (fun e => decide (e.1≠e.2))=true) :
    ∀ a : Fin n,(a,a)∉es := by
  intro a member
  have test := List.all_eq_true.mp passed (a,a) member
  exact (of_decide_eq_true test) rfl

theorem undirected_link {n : Nat} (s : Kind) (es : Edges n) (undirected : directed s=false)
    (w : Fin n → Bool) (a b : Fin n) :
    (∃ j,(b,j)∈DeletionCycleMasks.retained (adjacency s es) w (fun _ => false) a) ↔
      DeletionCliqueBudget.adjacent es a b ∧ w a=false ∧ w b=false := by
  constructor
  · rintro ⟨j,linked⟩
    obtain ⟨edge,left,right,_⟩ := (DeletionCycleMasks.retained_mem _ _ _ _ _).mp linked
    rcases (adjacency_mem s es a b j).mp edge with direct | reverse
    · exact ⟨Or.inl (List.mem_iff_get.mpr ⟨j,direct⟩),left,right⟩
    · exact ⟨Or.inr (List.mem_iff_get.mpr ⟨j,reverse.2⟩),left,right⟩
  · rintro ⟨(direct | reverse),left,right⟩
    · obtain ⟨j,eq⟩ := List.mem_iff_get.mp direct
      exact ⟨j,(DeletionCycleMasks.retained_mem _ _ _ _ _).mpr
        ⟨(adjacency_mem s es a b j).mpr (Or.inl eq),left,right,rfl⟩⟩
    · obtain ⟨j,eq⟩ := List.mem_iff_get.mp reverse
      exact ⟨j,(DeletionCycleMasks.retained_mem _ _ _ _ _).mpr
        ⟨(adjacency_mem s es a b j).mpr (Or.inr ⟨undirected,eq⟩),left,right,rfl⟩⟩

theorem walk_to_trail {n m : Nat} {out : Neighbors n m} {edge : Fin n → Fin n → Prop}
    {cut : Fin n → Bool}
    (label : ∀ a b,edge a b → cut a=false → cut b=false → ∃ j,(b,j)∈out a)
    {a b : Fin n} (walk : Walk edge cut a b) :
    ∃ xs,Trail out a xs b ∧ 0<xs.length := by
  induction walk with
  | step present x y =>
    obtain ⟨j,found⟩ := label _ _ present x y
    exact ⟨[_],Trail.step found (Trail.nil _),by simp⟩
  | append ab bc ih1 ih2 =>
    obtain ⟨left,pathLeft,positive⟩ := ih1
    obtain ⟨right,pathRight,_⟩ := ih2
    refine ⟨left++right,append pathLeft pathRight,?_⟩
    rw [List.length_append]
    omega

theorem trail_to_walk {n m : Nat} {out : Neighbors n m} {edge : Fin n → Fin n → Prop}
    {cut : Fin n → Bool}
    (label : ∀ a h,h∈out a → edge a h.1 ∧ cut a=false ∧ cut h.1=false)
    {a b : Fin n} {xs : List (Hop n m)} (walk : Trail out a xs b) (positive : 0<xs.length) :
    Walk edge cut a b := by
  induction walk with
  | nil => simp at positive
  | @step a b h rest live trail ih =>
    obtain ⟨edge,start,finish⟩ := label _ _ live
    have first := Walk.step edge start finish
    by_cases empty : rest=[]
    · subst rest
      cases trail
      exact first
    · exact Walk.append first (ih (List.length_pos_iff.mpr empty))

def withBudget {s : Nat} (k : Nat) {left right : (Fin s → Bool) → Prop}
    (same : ∀ w,left w ↔ right w) :
    WitnessEquiv {w // TightCoverBudget.selectedCount w≤k ∧ left w}
      {w // TightCoverBudget.selectedCount w≤k ∧ right w} :=
  (WitnessEquiv.refl (Fin s → Bool)).restrict _ _ (fun w => and_congr Iff.rfl (same w))

end NPFormal.DeletionCycleIncidence
