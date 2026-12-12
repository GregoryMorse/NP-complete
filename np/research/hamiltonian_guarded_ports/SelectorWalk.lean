import NPFormal.HamiltonianMatrix

namespace NPFormal.SelectorWalk

open PermutationMatrix HamiltonianMatrix

/-- A walk with its initial and final vertices kept separate. -/
def WalkBetween {A : Type} (edge : A → A → Prop) (start : A) (inside : List A) (finish : A) : Prop :=
  match inside with
  | [] => edge start finish
  | v :: tail => edge start v ∧ WalkBetween edge v tail finish

theorem join {A : Type} {edge : A → A → Prop} {s m t : A} {a b : List A}
    (left : WalkBetween edge s a m) (right : WalkBetween edge m b t) :
    WalkBetween edge s (a ++ m :: b) t := by
  induction a generalizing s with
  | nil => exact ⟨left,right⟩
  | cons v rest ih => exact ⟨left.1, ih left.2⟩

theorem map_walk {A B : Type} {edge : B → B → Prop} (f : A → B)
    {s t : A} {inside : List A}
    (valid : WalkBetween (fun a b => edge (f a) (f b)) s inside t) :
    WalkBetween edge (f s) (inside.map f) (f t) := by
  induction inside generalizing s with
  | nil => exact valid
  | cons v rest ih => exact ⟨valid.1,ih valid.2⟩

theorem indexed {A : Type} {edge : A → A → Prop} {s t : A} {inside : List A}
    (valid : WalkBetween edge s inside t) (i : Nat)
    (bound : i+1 < (s :: (inside ++ [t])).length) :
    edge ((s :: (inside ++ [t]))[i]'(by omega)) ((s :: (inside ++ [t]))[i+1]'bound) := by
  induction inside generalizing s i with
  | nil =>
    have zeroIndex : i=0 := by simp at bound; omega
    subst i
    exact valid
  | cons v rest ih =>
    cases i with
    | zero => exact valid.1
    | succ i => exact ih valid.2 i (Nat.lt_of_succ_lt_succ bound)

theorem of_indexed {A : Type} {edge : A → A → Prop} {s t : A} {inside : List A}
    (valid : ∀ i (bound : i+1 < (s :: (inside ++ [t])).length),
      edge ((s :: (inside ++ [t]))[i]'(by omega)) ((s :: (inside ++ [t]))[i+1]'bound)) :
    WalkBetween edge s inside t := by
  induction inside generalizing s with
  | nil => exact valid 0 (by simp)
  | cons v rest ih =>
    refine ⟨valid 0 (by simp),?_⟩
    exact ih (fun i bound => valid (i+1) (Nat.succ_lt_succ bound))

def permutationOfWord {n : Nat} (word : List (Fin n)) (size : word.length=n)
    (unique : word.Nodup) (complete : ∀ u : Fin n, u ∈ word) : Permutation n := by
  let read := fun j : Fin n => word[j.val]'(by rw [size]; exact j.isLt)
  refine ⟨read,?_,?_⟩
  · intro j k same
    exact Fin.ext ((unique.getElem_inj).mp same)
  · intro u
    obtain ⟨j,bound,found⟩ := List.mem_iff_getElem.mp (complete u)
    exact ⟨⟨j,by rwa [size] at bound⟩,found⟩

theorem permutationOfWord_at {n : Nat} (word : List (Fin n)) (size : word.length=n)
    (unique : word.Nodup) (complete : ∀ u : Fin n, u ∈ word) (j : Fin n) :
    (permutationOfWord word size unique complete).val j = word[j.val]'(by rw [size]; exact j.isLt) :=
  rfl

theorem permutationOfWord_traversal {n : Nat} (adjacent : Fin n → Fin n → Bool)
    (root : Fin n) (inside : List (Fin n)) (size : (root::inside).length=n)
    (unique : (root::inside).Nodup) (complete : ∀ u, u ∈ root::inside)
    (valid : WalkBetween (fun u v => adjacent u v = true) root inside root) :
    Traversal adjacent (permutationOfWord (root::inside) size unique complete).val := by
  intro i
  have within : i.val < (root::inside).length := by rw [size]; exact i.isLt
  have extended : i.val+1 < (root :: (inside ++ [root])).length := by
    change i.val+1 < ((root::inside) ++ [root]).length
    rw [List.length_append,size]
    exact Nat.succ_lt_succ i.isLt
  have step := indexed valid i.val extended
  change adjacent (((root::inside) ++ [root])[i.val]'(by change i.val < (root::(inside++[root])).length; omega))
    (((root::inside) ++ [root])[i.val+1]'extended) = true at step
  rw [List.getElem_append_left within] at step
  change adjacent ((root::inside)[i.val]'within)
    ((root::inside)[(next i).val]'(by rw [size]; exact (next i).isLt)) = true
  by_cases forward : i.val+1<n
  · have advance : (next i).val=i.val+1 := Nat.mod_eq_of_lt forward
    have insideNext : i.val+1 < (root::inside).length := by rwa [size]
    rw [List.getElem_append_left insideNext] at step
    simpa only [advance] using step
  · have lastIndex : i.val+1=n := by have := i.isLt; omega
    have atEnd : (root::inside).length ≤ i.val+1 := by rw [size,lastIndex]; exact Nat.le_refl n
    rw [List.getElem_append_right atEnd] at step
    have wrap : (next i).val=0 := by
      change (i.val+1)%n=0
      rw [lastIndex,Nat.mod_self]
    have first : i.val+1-(root::inside).length=0 := by omega
    simpa [first,wrap] using step

end NPFormal.SelectorWalk
