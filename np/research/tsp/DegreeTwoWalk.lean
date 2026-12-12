import DegreeTwoWeights
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace NPFormal.DegreeTwoWalk
open DegreeTwoWeights

structure Graph (n : Nat) where
  adjacent : Fin n → Fin n → Bool
  symmetric : ∀ a b,adjacent a b=adjacent b a
  loopless : ∀ a,adjacent a a=false
  two : ∀ a,degree adjacent a=2

def neighbors {n : Nat} (g : Graph n) (a : Fin n) : List (Fin n) :=
  (List.finRange n).filter (fun b => a != b && g.adjacent a b)

theorem neighbors_length {n : Nat} (g : Graph n) (a : Fin n) : (neighbors g a).length=2 :=
  g.two a

theorem mem_neighbors {n : Nat} (g : Graph n) (a b : Fin n) :
    b∈neighbors g a ↔ g.adjacent a b=true := by
  have different (yes : g.adjacent a b=true) : a≠b := by
    rintro rfl
    rw [g.loopless] at yes
    cases yes
  exact ⟨fun h => (Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2).2,
    fun h => List.mem_filter.mpr ⟨List.mem_finRange _,Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (different h),h⟩⟩⟩

def candidate {n : Nat} (g : Graph n) (a : Fin n) (i : Fin 2) : Fin n :=
  (neighbors g a).get ⟨i.val,by rw [neighbors_length];exact i.isLt⟩

theorem adjacent_candidate {n : Nat} (g : Graph n) (a : Fin n) (i : Fin 2) :
    g.adjacent a (candidate g a i)=true :=
  (mem_neighbors g a _).mp (List.get_mem _ _)

theorem candidate_ne {n : Nat} (g : Graph n) (a : Fin n) : candidate g a 0≠candidate g a 1 := by
  have unique : (neighbors g a).Nodup := (List.nodup_finRange n).filter _
  intro same
  have zero : 0<(neighbors g a).length := by simp [neighbors_length]
  have one : 1<(neighbors g a).length := by simp [neighbors_length]
  have eq : 0=1 := List.Nodup.eq_of_getElem_eq unique zero one same
  cases eq

theorem candidates {n : Nat} (g : Graph n) (a b : Fin n) (edge : g.adjacent a b=true) :
    b=candidate g a 0 ∨ b=candidate g a 1 := by
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp ((mem_neighbors g a b).mpr edge)
  have bound : i.val<2 := by simpa only [neighbors_length] using i.isLt
  have positions : i.val=0 ∨ i.val=1 := by omega
  rcases positions with p | p
  · exact Or.inl (hi.symm.trans (congrArg (neighbors g a).get (Fin.ext p)))
  · exact Or.inr (hi.symm.trans (congrArg (neighbors g a).get (Fin.ext p)))

def first {n : Nat} (g : Graph n) (a : Fin n) : Fin n :=
  if (candidate g a 0).val<(candidate g a 1).val then candidate g a 0 else candidate g a 1

def other {n : Nat} (g : Graph n) (a before : Fin n) : Fin n :=
  if candidate g a 0=before then candidate g a 1 else candidate g a 0

theorem first_edge {n : Nat} (g : Graph n) (a : Fin n) :
    g.adjacent a (first g a)=true := by
  unfold first
  split <;> exact adjacent_candidate g a _

theorem first_min {n : Nat} (g : Graph n) (a b : Fin n) (edge : g.adjacent a b=true)
    (different : first g a≠b) : (first g a).val<b.val := by
  rcases candidates g a b edge with eq | eq
  · subst b
    unfold first at different ⊢
    split at different
    · exact False.elim (different rfl)
    · rename_i h
      rw [ite_eq_right h]
      have ne : (candidate g a 0).val≠(candidate g a 1).val := fun e => candidate_ne g a (Fin.ext e)
      omega
  · subst b
    unfold first at different ⊢
    split at different
    · rename_i h
      rwa [ite_eq_left h]
    · exact False.elim (different rfl)

theorem other_edge {n : Nat} (g : Graph n) (a before : Fin n) :
    g.adjacent a (other g a before)=true := by
  unfold other
  split <;> exact adjacent_candidate g a _

theorem other_ne {n : Nat} (g : Graph n) (a before : Fin n) : other g a before≠before := by
  unfold other
  split
  · rename_i same
    exact same ▸ (candidate_ne g a).symm
  · assumption

theorem two_neighbors {n : Nat} (g : Graph n) {a b c : Fin n}
    (front : g.adjacent a b=true) (back : g.adjacent a c=true) (different : b≠c)
    (v : Fin n) (edge : g.adjacent a v=true) : v=b ∨ v=c := by
  rcases candidates g a b front with x | x <;> rcases candidates g a c back with y | y
  · exact False.elim (different (x.trans y.symm))
  · simpa only [x,y] using candidates g a v edge
  · exact (candidates g a v edge).elim (fun h => Or.inr (h.trans y.symm)) (fun h => Or.inl (h.trans x.symm))
  · exact False.elim (different (x.trans y.symm))

def pair {n : Nat} (g : Graph n) (root : Fin n) : Nat → Fin n × Fin n
  | 0 => (root,first g root)
  | k+1 =>
    let (a,b) := pair g root k
    (b,other g b a)

def visit {n : Nat} (g : Graph n) (root : Fin n) (k : Nat) : Fin n := (pair g root k).1

theorem at_zero {n : Nat} (g : Graph n) (root : Fin n) : visit g root 0=root := rfl

theorem at_one {n : Nat} (g : Graph n) (root : Fin n) : visit g root 1=first g root := rfl

theorem step {n : Nat} (g : Graph n) (root : Fin n) (k : Nat) :
    g.adjacent (visit g root k) (visit g root (k+1))=true := by
  cases k with
  | zero => exact first_edge g root
  | succ k =>
    change g.adjacent (pair g root k).2 (other g (pair g root k).2 (pair g root k).1)=true
    exact other_edge g _ _

theorem no_backtrack {n : Nat} (g : Graph n) (root : Fin n) (k : Nat) :
    visit g root (k+2)≠visit g root k := by
  change other g (pair g root k).2 (pair g root k).1≠(pair g root k).1
  exact other_ne g _ _

def Simple {n : Nat} (g : Graph n) (root : Fin n) (k : Nat) : Prop :=
  ∀ i j, i<k → j<k → visit g root i=visit g root j → i=j

theorem failure {P : Nat → Prop} (initial : P 0) (n : Nat) (failed : ¬P (n+1)) :
    ∃ k, k≤n ∧ P k ∧ ¬P (k+1) := by
  induction n with
  | zero => exact ⟨0,Nat.le_refl _,initial,failed⟩
  | succ n ih =>
    by_cases earlier : P (n+1)
    · exact ⟨n+1,Nat.le_refl _,earlier,failed⟩
    · obtain ⟨k,le,h,bad⟩ := ih earlier
      exact ⟨k,by omega,h,bad⟩

theorem previous_repeat {n : Nat} (g : Graph n) (root : Fin n) (k : Nat)
    (before : Simple g root k) (after : ¬Simple g root (k+1)) :
    ∃ i, i<k ∧ visit g root i=visit g root k := by
  apply Classical.byContradiction
  intro missing
  apply after
  intro i j hi hj same
  by_cases a : i=k
  · by_cases b : j=k
    · omega
    · subst i
      exact False.elim (missing ⟨j,by omega,same.symm⟩)
  · by_cases b : j=k
    · subst j
      exact False.elim (missing ⟨i,by omega,same⟩)
    · exact before i j (by omega) (by omega) same

theorem repeat_only_root {n : Nat} (g : Graph n) (root : Fin n) {i k : Nat} (earlier : i<k)
    (simple : Simple g root k) (repeated : visit g root i=visit g root k) : i=0 := by
  by_cases origin : i=0
  · exact origin
  have gap : i+1<k := by
    by_cases near : i+1=k
    · have edge := step g root i
      rw [near,← repeated,g.loopless] at edge
      cases edge
    · omega
  let a := i-1
  let b := i+1
  have be : a+1=i := by dsimp [a]; omega
  have left : g.adjacent (visit g root i) (visit g root a)=true := by
    rw [g.symmetric]
    exact be ▸ step g root a
  have distinct : visit g root b≠visit g root a := fun h =>
    no_backtrack g root a (by simpa only [show a+2=b by dsimp [a,b]; omega] using h)
  let j := k-1
  have last : j+1=k := by dsimp [j]; omega
  have arrival := step g root j
  rw [last,← repeated,g.symmetric] at arrival
  rcases two_neighbors g (step g root i) left distinct (visit g root j) arrival with same | same
  · have eq := simple j b (by dsimp [j]; omega) gap same
    have index : i+2=k := by dsimp [j,b] at eq; omega
    exact False.elim (no_backtrack g root i (by rw [index]; exact repeated.symm))
  · have eq := simple j a (by dsimp [j]; omega) (by dsimp [a]; omega) same
    dsimp [j,a] at eq
    omega

theorem first_return {n : Nat} (g : Graph n) (root : Fin n) :
    ∃ k, 3≤k ∧ k≤n ∧ Simple g root k ∧ visit g root k=root := by
  have tooMany : ¬ Simple g root (n+1) := by
    intro injective
    have capacity := FiniteGraphCounts.retained_vertices
      (fun i : Fin (n+1) => visit g root i.val)
      (fun a b same => Fin.ext (injective _ _ a.isLt b.isLt same))
    omega
  obtain ⟨k,hi,simple,failed⟩ := failure (P:=Simple g root)
    (fun i _ h => False.elim (Nat.not_lt_zero i h)) n tooMany
  obtain ⟨i,earlier,repeated⟩ := previous_repeat g root k simple failed
  have origin := repeat_only_root g root earlier simple repeated
  subst i
  have closed : visit g root k=root := repeated.symm
  refine ⟨k,?_,hi,simple,closed⟩
  by_cases one : k=1
  · have edge := step g root 0
    change g.adjacent root (visit g root 1)=true at edge
    rw [← one,closed,g.loopless] at edge
    cases edge
  by_cases two : k=2
  · exact False.elim (no_backtrack g root 0 (by simpa only [two,Nat.zero_add,at_zero] using closed))
  omega

end NPFormal.DegreeTwoWalk
