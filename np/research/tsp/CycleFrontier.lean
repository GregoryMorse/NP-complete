import DegreeTwoTour
import BoundedFrontier
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.CycleFrontier
open PermutationMatrix HamiltonianMatrix TraversalNeighbors
open BoundedFrontier (rounds step)
open WalkComponents (Connected)

theorem next_val {n : Nat} (i : Fin n) :
    (next i).val=(if i.val+1<n then i.val+1 else 0) := by
  have lt := i.isLt
  by_cases before : i.val+1<n
  · simp [next,before,Nat.mod_eq_of_lt before]
  · have ends : i.val+1=n := by omega
    change (i.val+1)%n=_
    rw [ite_eq_right before,ends,Nat.mod_self]

theorem previous_val {n : Nat} (large : 2≤n) (i : Fin n) :
    (previous i).val=(if i.val=0 then n-1 else i.val-1) := by
  by_cases atZero : i.val=0
  · have eq : i=zero n large := Fin.ext atZero
    rw [ite_eq_left atZero,eq,previous_zero]
    rfl
  · rw [ite_eq_right atZero]
    let before : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
    have succ : next before=i := by
      apply Fin.ext
      have eq : before.val+1=i.val := by change i.val-1+1=i.val; omega
      rw [next_val,eq,ite_eq_left i.isLt]
    exact congrArg Fin.val ((congrArg previous succ).symm.trans (previous_next large before))

theorem step_cycle {n : Nat} (large : 3≤n) (p : Permutation n)
    (root : Fin n) (old : Fin n → Bool) (atRoot : old root=true) (i : Fin n) :
    step (SortedTourMask.adjacent p) root old (p.val i)=
      (old (p.val i) || (old (p.val (next i)) || old (p.val (previous i)))) := by
  by_cases rootHit : p.val i=root
  · simp [step,rootHit,atRoot]
  · apply Bool.eq_iff_iff.mpr
    simp only [step,ite_eq_right rootHit,Bool.or_eq_true,List.any_eq_true,Bool.and_eq_true]
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨v,_,_,edge,seen⟩
      rcases (SortedTourMask.neighbors large p i v).mp edge with forward | backward
      · exact Or.inl (forward ▸ seen)
      · exact Or.inr (backward ▸ seen)
    · intro seen
      have showNeighbor (j : Fin n) (different : i≠j) (edge : SortedTourMask.adjacent p (p.val i) (p.val j)=true)
          (reached : old (p.val j)=true) :
          ∃ v, v∈List.finRange n ∧ (p.val i != v)=true ∧ SortedTourMask.adjacent p (p.val i) v=true ∧ old v=true :=
        ⟨p.val j,List.mem_finRange _,bne_iff_ne.mpr (fun eq => different (p.property.1 _ _ eq)),edge,reached⟩
      rcases seen with forward | backward
      · exact showNeighbor (next i) (Ne.symm (next_ne (by omega) i)) (SortedTourMask.edge_step p i) forward
      · have different : i≠previous i := by
          intro same
          have eq := congrArg next same
          rw [next_previous (by omega)] at eq
          exact next_ne (by omega) i eq
        exact showNeighbor (previous i) different ((SortedTourMask.neighbors large p i _).mpr (Or.inr rfl)) backward

theorem distance {n : Nat} (large : 3≤n) (p : Permutation n) (k : Nat) (i : Fin n) :
    rounds (SortedTourMask.adjacent p) (p.val (zero n (by omega))) k (p.val i)=true ↔
      i.val≤k ∨ n-i.val≤k := by
  let root := p.val (zero n (by omega))
  induction k generalizing i with
  | zero =>
    change (p.val i==root)=true ↔ i.val≤0 ∨ n-i.val≤0
    rw [beq_iff_eq]
    refine ⟨fun h => Or.inl (Nat.le_of_eq (congrArg Fin.val (p.property.1 _ _ h))),?_⟩
    intro bound
    exact congrArg p.val (Fin.ext (by change i.val=0; have := i.isLt; omega))
  | succ k ih =>
    change step (SortedTourMask.adjacent p) root (rounds (SortedTourMask.adjacent p) root k) (p.val i)=true ↔ _
    rw [step_cycle large p root _ (BoundedFrontier.root_reached _ _ _) i]
    have base : 2≤n := by omega
    simp only [Bool.or_eq_true,ih,next_val,previous_val base]
    have bound := i.isLt
    by_cases atZero : i.val=0 <;> by_cases endStep : i.val+1<n <;>
      simp only [atZero,endStep,ite_true,ite_false] <;> omega

theorem rounds_cycle {n : Nat} (large : 3≤n) (p : Permutation n) (k : Nat) :
    (∀ v, rounds (SortedTourMask.adjacent p) (p.val (zero n (by omega))) k v=true) ↔ n/2≤k := by
  refine ⟨?_,?_⟩
  · intro full
    let middle : Fin n := ⟨n/2,by omega⟩
    have h := (distance large p k middle).mp (full (p.val middle))
    change n/2≤k ∨ n-n/2≤k at h
    omega
  · intro enough v
    obtain ⟨i,rfl⟩ := p.property.2 v
    have bound := i.isLt
    exact (distance large p k i).mpr (by omega)

/-- Every connected simple degree-two input has exactly the same required round count. -/
theorem sharp {n : Nat} (large : 3≤n) (g : DegreeTwoWalk.Graph n) (root : Fin n) (k : Nat) :
    (∀ v, rounds g.adjacent root k v=true) ↔ (∀ v, Connected g.adjacent root v) ∧ n/2≤k := by
  have prove (connected : ∀ v, Connected g.adjacent root v) :
      (∀ v, rounds g.adjacent root k v=true) ↔ n/2≤k := by
    let p := DegreeTwoTour.decode g root connected
    have edges : SortedTourMask.adjacent p=g.adjacent := DegreeTwoTour.decode_edges large g root connected
    have starts : p.val (zero n (by omega))=root := rfl
    simpa only [edges,starts] using rounds_cycle large p k
  exact ⟨fun all =>
    let paths := fun v => BoundedFrontier.sound g.adjacent g.symmetric root k v (all v)
    ⟨paths,(prove paths).mp all⟩,fun ⟨paths,depth⟩ => (prove paths).mpr depth⟩

end NPFormal.CycleFrontier
