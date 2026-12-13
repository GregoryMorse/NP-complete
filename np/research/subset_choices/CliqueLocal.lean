import CliqueWeights
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false

namespace SubsetChoices
open NPFormal
open FiniteRegions OrCubeBounds LocalTupleClauses LocalTupleGraph
namespace CliqueCost

variable {d c : Nat}

/-- A lower bound on local fibers suffices for both decision and counting. -/
structure Covers (rs : List (Cube d)) (k : Nat) : Prop where
  zero : excludesZero rs
  hot : ∀ w : Fin d → Bool,(List.finRange d).any w=true →
    k≤card rs (fun a => holds a w)

theorem fromUniform (rs : List (Cube d)) (law : Uniform rs c) : Covers rs c where
  zero := uniform_noZero rs law
  hot w good := by rw [law,ite_eq_left good]; exact Nat.le_refl c

theorem fromSupport (rs : List (Cube d)) (law : ∀ w,
    (∃ a∈rs,holds a w=true) ↔ (List.finRange d).any w=true) : Covers rs 1 where
  zero a seen := by
    apply Bool.eq_false_iff.mpr
    intro ok
    have h := (law _).mp ⟨a,seen,ok⟩
    simp at h
  hot w good := by
    obtain ⟨a,seen,ok⟩ := (law w).mpr good
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨seen,ok⟩)

theorem lowerMass {A B : Type} (xs : List A) (ys : List B) (test : A → B → Bool)
    (bounds : ∀ i,c≤card ys (test i)) :
    c*xs.length≤mass ys (fun y => card xs (fun x => test x y)) := by
  rw [← card_swap,← mass_const]
  exact mass_le _ _ _ (fun i _ => bounds i)

/-- The pin charge is the complement of the variable-to-choice edges.
    Keeping all quantities additive avoids truncated subtraction. -/
theorem localBound (n : Nat) (size : d≤n) (rs : List (Cube d)) (law : Covers rs c) :
    c*d≤rs.length ∧
    mass rs pins + c*((2*n-d)*d+pairs d) ≤ 2*n*rs.length := by
  have oneBound (i : Fin d) : c≤card rs (fun a => holds a (one i)) :=
    law.hot _ (List.any_eq_true.mpr ⟨i,List.mem_finRange i,by simp [one]⟩)
  have both (q : Fin d × Fin d) : c≤card rs (fun a => holds a (two q.1 q.2)) :=
    law.hot _ (List.any_eq_true.mpr ⟨q.1,List.mem_finRange q.1,by simp [two]⟩)
  refine ⟨(singleton_lower rs law.zero oneBound).1,?_⟩
  have s := lowerMass (List.finRange d) rs (fun i a => holds a (one i)) oneBound
  rw [List.length_finRange] at s
  have t := lowerMass (PermutationMatrix.pairs d) rs (fun q a => holds a (two q.1 q.2)) both
  have h := mass_le_const rs (fun a => pins a+((2*n-d)*singles a+doubles a))
    (2*n) (fun a mem => weight n size a (law.zero a mem))
  rw [mass_add,mass_add,mass_mul] at h
  rw [Nat.mul_add c,Nat.mul_left_comm c]
  exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add (Nat.mul_le_mul_left _ s) t) _) h

theorem attained (n d c : Nat) (size : d≤n) :
    mass (prefixRows d c) pins + c*((2*n-d)*d+pairs d) =
      2*n*(prefixRows d c).length := by
  rw [prefix_length,prefix_cost,← Nat.mul_add,Nat.mul_left_comm (2*n) c d]
  apply congrArg (c*·)
  have same := Nat.add_mul (2*n-d) d d
  rw [Nat.sub_add_cancel (by omega : d≤2*n)] at same
  have h := pairs_twice d
  unfold pairs at *
  omega

theorem localOptimal (n : Nat) (size : d≤n) (rs : List (Cube d)) (law : Covers rs c)
    {k : Nat} (le : k≤c) :
    (prefixRows d k).length≤rs.length ∧
    mass rs pins + 2*n*(prefixRows d k).length ≤ mass (prefixRows d k) pins + 2*n*rs.length := by
  obtain ⟨count,cost⟩ := localBound n size rs law
  refine ⟨by rw [prefix_length]; exact Nat.le_trans (Nat.mul_le_mul_right _ le) count,?_⟩
  have h := attained n d k size
  have lift := Nat.mul_le_mul_right ((2*n-d)*d+pairs d) le
  omega

theorem width_le (p : CNF) (j : Index p) : width p j≤p.n := by
  have h := (unique_variables p (row p j) (List.get_mem _ j)).length_le_of_subset
    (l₂:=List.finRange p.n) (fun i _ => List.mem_finRange i)
  simpa only [List.length_map,List.length_finRange] using h

end CliqueCost
end SubsetChoices
